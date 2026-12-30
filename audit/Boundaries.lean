import Std

/- Standalone local geometry only. Intervals are half open. -/
namespace Referee1186

def Inside (a d left right : Int) : Prop :=
  left ≤ a ∧ a + 3*d < right

theorem overlap (a d cut : Int) (positive : 0 < d)
    (first : Inside a d 0 cut) (second : Inside a d (cut-3) right) : False := by
  unfold Inside at *
  omega

theorem four_is_unsafe (cut : Int) (h : 4 ≤ cut) :
    Inside (cut-4) 1 0 cut ∧ Inside (cut-4) 1 (cut-4) cut := by
  unfold Inside
  omega

theorem clipped (s L t : Int) :
    35 ≤ min t (s+L) - max 0 s ↔
      35 ≤ L ∧ 35 ≤ t ∧ 35-L ≤ s ∧ s ≤ t-35 := by
  omega

theorem hit_start (y r L t s : Int) (valid : Inside y r 0 t) :
    Inside y r (max 0 s) (min t (s+L)) ↔ y+3*r-L+1 ≤ s ∧ s ≤ y := by
  unfold Inside at *
  omega

theorem base_cap (y r L t : Int) (len : 35 ≤ t) (width : 35 ≤ L) (fits : 3*r < L) :
    max 0 (min (t-35) y - max (35-L) (y+3*r-L+1) + 1) ≤
      min (t+L-69) (L-3*r) := by
  omega

theorem fixed_offset (y i s s' : Int) (h : y = s+i) (h' : y = s'+i) : s = s' := by
  omega

theorem saturated (r L t : Int) (step : 1 ≤ r) (len : 70 ≤ t) :
    min (t+L-69) (L-3*r) = L-3*r := by
  omega

end Referee1186
#print axioms Referee1186.overlap
#print axioms Referee1186.four_is_unsafe
#print axioms Referee1186.clipped
#print axioms Referee1186.hit_start
#print axioms Referee1186.base_cap
#print axioms Referee1186.fixed_offset
#print axioms Referee1186.saturated
