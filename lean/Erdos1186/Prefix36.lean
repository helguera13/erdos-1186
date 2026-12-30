import Erdos1186.Search434

namespace Rough1186.Search434

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem check36 : check 2 36 := by
  unfold check
  iterate 6
    all_goals (apply fork; decide)
  all_goals decide +kernel

theorem through36 (m : ℕ) (hm : m ≤ 36) (c : Colour) :
    short m ≤ (hits m c).card := by
  have hs : short m ≤ 2 := by unfold short; omega
  simpa only [min_eq_right hs] using (check_sound check36 m hm c).1

#print axioms check36
#print axioms through36

end Rough1186.Search434
