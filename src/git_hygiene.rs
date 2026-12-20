use std::path::{Component, Path};
use std::process::Command;
use thiserror::Error;

/// Safe Git configuration overrides enforced on every TCB Git invocation (§4bis invariant 3).
/// Note: for adversarial isolation, always invoke against a TCB-controlled bare repo clone,
/// never directly on an agent-writable `.git/config`.
pub const SAFE_GIT_CONFIG_ARGS: &[&str] = &[
    "--no-pager",
    "-c",
    "core.hooksPath=/dev/null",
    "-c",
    "core.fsmonitor=false",
    "-c",
    "core.attributesFile=/dev/null",
    "-c",
    "core.sshCommand=/bin/false",
    "-c",
    "diff.external=",
    "-c",
    "protocol.ext.allow=never",
    "-c",
    "filter.lfs.smudge=",
    "-c",
    "filter.lfs.clean=",
    "-c",
    "filter.lfs.process=",
];

#[derive(Debug, Error)]
pub enum HygieneError {
    #[error("path escapes snapshot root or contains forbidden traversal: {0}")]
    PathEscape(String),
    #[error("symlink/reparse-point encountered at `{0}` (fail-closed -> INCONCLUSIVE)")]
    ForbiddenSymlink(String),
    #[error("special non-regular file encountered at `{0}` (fail-closed -> INCONCLUSIVE)")]
    ForbiddenSpecialFile(String),
    #[error("I/O error while inspecting snapshot path `{path}`: {source}")]
    Io {
        path: String,
        #[source]
        source: std::io::Error,
    },
}

/// Build a `git` command hardened against `.git/config`, system/global config, and pager tricks.
pub fn safe_git_command(repo_dir: &Path) -> Command {
    let mut cmd = Command::new("git");
    cmd.env("GIT_CONFIG_NOSYSTEM", "1");
    cmd.env("GIT_CONFIG_GLOBAL", if cfg!(windows) { "NUL" } else { "/dev/null" });
    cmd.env("GIT_TERMINAL_PROMPT", "0");
    cmd.args(SAFE_GIT_CONFIG_ARGS);
    cmd.arg("-C");
    cmd.arg(repo_dir);
    cmd
}

/// Validate that a candidate-relative path stays strictly inside the snapshot root
/// without `..`, drive prefixes, or absolute components.
pub fn validate_relative_snapshot_path(rel_path: &Path) -> Result<(), HygieneError> {
    if rel_path.is_absolute() {
        return Err(HygieneError::PathEscape(rel_path.display().to_string()));
    }
    for comp in rel_path.components() {
        match comp {
            Component::Normal(_) | Component::CurDir => continue,
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(HygieneError::PathEscape(rel_path.display().to_string()));
            }
        }
    }
    Ok(())
}

/// Recursively verify that an exported snapshot directory (including `root` itself)
/// contains only regular files and directories — zero symlinks, FIFOs, sockets, or devices.
pub fn check_snapshot_tree(root: &Path) -> Result<usize, HygieneError> {
    let root_meta = std::fs::symlink_metadata(root).map_err(|source| HygieneError::Io {
        path: root.display().to_string(),
        source,
    })?;
    if root_meta.file_type().is_symlink() {
        return Err(HygieneError::ForbiddenSymlink(root.display().to_string()));
    }
    if !root_meta.is_dir() {
        return Err(HygieneError::ForbiddenSpecialFile(root.display().to_string()));
    }

    let mut count = 0usize;
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let entries = std::fs::read_dir(&dir).map_err(|source| HygieneError::Io {
            path: dir.display().to_string(),
            source,
        })?;
        for entry in entries {
            let entry = entry.map_err(|source| HygieneError::Io {
                path: dir.display().to_string(),
                source,
            })?;
            let path = entry.path();
            let meta = std::fs::symlink_metadata(&path).map_err(|source| HygieneError::Io {
                path: path.display().to_string(),
                source,
            })?;
            if meta.file_type().is_symlink() {
                return Err(HygieneError::ForbiddenSymlink(path.display().to_string()));
            }
            if meta.is_dir() {
                stack.push(path);
            } else if meta.is_file() {
                count += 1;
            } else {
                return Err(HygieneError::ForbiddenSpecialFile(path.display().to_string()));
            }
        }
    }
    Ok(count)
}
