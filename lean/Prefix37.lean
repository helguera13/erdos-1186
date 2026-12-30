import Erdos1186.Search434

namespace Rough1186.Search434

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem check37 : check 3 37 := by
  unfold check
  iterate 8
    all_goals (apply fork; decide)
  all_goals decide +kernel

theorem through37 (m : ℕ) (hm : m ≤ 37) (c : Colour) :
    short m ≤ (hits m c).card := by
  have hs : short m ≤ 3 := by unfold short; omega
  simpa only [min_eq_right hs] using (check_sound check37 m hm c).1

#print axioms check37
#print axioms through37

end Rough1186.Search434
