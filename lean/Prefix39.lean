import Erdos1186.Fast434

namespace Rough1186.Fast434

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem check39 : check 5 39 := by
  unfold check
  iterate 11
    all_goals (apply fork; decide)
  all_goals decide +kernel

theorem through39 (m : ℕ) (hm : m ≤ 39) (c : Colour) :
    short m ≤ (hits m c).card := by
  have hs : short m ≤ 5 := by unfold short; omega
  simpa only [min_eq_right hs] using (check_sound check39 m hm c).1

#print axioms check39
#print axioms through39

end Rough1186.Fast434
