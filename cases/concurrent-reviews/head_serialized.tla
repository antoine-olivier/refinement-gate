---- MODULE ConcurrentReviewsSerialized ----
\* Weakened candidate model: accidentally serializes reviews (Cardinality <= 1).
\* TLC passes green on a buggy reducer that clears ALL pending reviews on approve!
EXTENDS FiniteSets

VARIABLES pending

Init == pending = {}

ParkA == pending = {} /\ pending' = {"A"}
ParkB == pending = {} /\ pending' = {"B"}
ApproveA == "A" \in pending /\ pending' = {}
ApproveB == "B" \in pending /\ pending' = {}

Next == ParkA \/ ParkB \/ ApproveA \/ ApproveB

Safe == Cardinality(pending) <= 2

Spec == Init /\ [][Next]_pending
====
