import Erdos1186.Fast434

namespace Rough1186.Fast434

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem check38 : check 4 38 := by
  unfold check
  iterate 10
    all_goals (apply fork; decide)
  all_goals decide +kernel

theorem through38 (m : ℕ) (hm : m ≤ 38) (c : Colour) :
    short m ≤ (hits m c).card := by
  have hs : short m ≤ 4 := by unfold short; omega
  simpa only [min_eq_right hs] using (check_sound check38 m hm c).1

#print axioms check38
#print axioms through38

end Rough1186.Fast434
