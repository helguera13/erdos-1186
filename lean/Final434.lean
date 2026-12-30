import Erdos1186.Interface
import Erdos1186.Interval434
import Erdos1186.Suffix47
import Prefix39

namespace Rough1186

open Search434

-- Exactly the residual short exclusions and one coverage assertion.
theorem interval434_of_remaining
    (mid : ∀ m : ℕ, 40 ≤ m → m ≤ 43 → ∀ c : Colour, m - 34 ≤ (hits m c).card)
    (low : Covered47) : 1 / 434 < delta4 := by
  apply Witness.interval434
  apply tests_of_cover low
  intro m hm c
  by_cases hs : m ≤ 39
  · exact Fast434.through39 m hs c
  rw [show short m = m-34 by unfold short; omega]
  exact mid m (by omega) hm c

-- One exhaustive run would also suffice, without reference to a cover.
theorem interval434_of_scan (h : check 13 50 = true) : 1 / 434 < delta4 :=
  Witness.interval434 (tests_of_check h)

#check interval434_of_remaining
#check interval434_of_scan
#print axioms Witness.exactUnits
#print axioms Witness.feasible_tail
#print axioms Witness.all_points
#print axioms Witness.interval434
#print axioms Fast434.through39
#print axioms all_replay
#print axioms interval434_of_remaining
#print axioms interval434_of_scan

end Rough1186
