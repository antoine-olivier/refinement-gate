---- MODULE ConcurrentReviewsBase ----
\* Baseline model (poteto/noodle concurrent pending reviews).
\* Permits two orders A and B to have reviews parked concurrently.
EXTENDS FiniteSets

VARIABLES pending, droppedOther

Init == pending = {} /\ droppedOther = FALSE

ParkA == "A" \notin pending /\ pending' = pending \cup {"A"} /\ droppedOther' = droppedOther
ParkB == "B" \notin pending /\ pending' = pending \cup {"B"} /\ droppedOther' = droppedOther
ApproveA == "A" \in pending /\ pending' = pending \ {"A"} /\ droppedOther' = ("B" \in pending /\ "B" \notin pending')
ApproveB == "B" \in pending /\ pending' = pending \ {"B"} /\ droppedOther' = ("A" \in pending /\ "A" \notin pending')

Next == ParkA \/ ParkB \/ ApproveA \/ ApproveB

\* Protected property: approving one order must never silently drop the other pending review.
Safe == ~droppedOther

Spec == Init /\ [][Next]_<<pending, droppedOther>>
====
