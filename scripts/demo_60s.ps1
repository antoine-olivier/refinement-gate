param(
    [string]$NoodleRepo = (Join-Path (Split-Path $PSScriptRoot -Parent) "..\noodle"),
    [string]$DockerImage = "refinement-gate:v0.1.0"
)
$ErrorActionPreference = "Stop"
$RepoRoot = Split-Path $PSScriptRoot -Parent

Write-Host "`n=== RefinementGate: Two runs passed. Did the second verify less? ===" -ForegroundColor Cyan
Write-Host "Repo: $RepoRoot"
Write-Host "Noodle target: $NoodleRepo`n"

Write-Host "[1/3] Running Rust invariant suite..." -ForegroundColor Yellow
cargo test --locked --manifest-path (Join-Path $RepoRoot "Cargo.toml")
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

if (Test-Path (Join-Path $NoodleRepo "cmd\refinement_replay\main.go")) {
    Write-Host "`n[2/3] Replaying witness against REAL poteto/noodle Go reducer..." -ForegroundColor Yellow
    go -C $NoodleRepo run ./cmd/refinement_replay --events "Review(A),Review(B),Approve(A)"
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
} else {
    Write-Host "`n[2/3] Skipping noodle Go replay (pass -NoodleRepo <path> to enable)." -ForegroundColor DarkYellow
}

Write-Host "`n[3/3] Running WeakeningBench inside isolated Docker TCB (--network=none --read-only --cap-drop=ALL)..." -ForegroundColor Yellow
$BenchDir = Join-Path $RepoRoot "cases\weakening-bench"
docker run --rm --network=none --read-only --cap-drop=ALL -v "${BenchDir}:/bench:ro" $DockerImage bench --dir /bench --trust-level isolated_tcb
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

Write-Host "`n=== Done: ALLOW (0) / BLOCK (1) / INCONCLUSIVE (2, fail-closed) ===" -ForegroundColor Green
