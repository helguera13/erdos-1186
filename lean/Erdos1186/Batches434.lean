import Erdos1186.Verify434

namespace Rough1186

-- Share the evaluation at a prefix across the whole following interval.
structure Batch434 where
  start : ℕ
  height : ℕ
  points : List Edge

def batchCheck (w : List Edge) (p : Plan434) (b : Batch434) : Bool :=
  decide (b.height ≤ (score434 p b.start + 9999999) / 10000000) &&
    b.points.all fun e => decide (2 ≤ e.1 ∧ b.start ≤ e.1 ∧
      fastBase w e.1 + e.2 ≤ 10000000 * b.height)

theorem batches_sound {w : List Edge} {p : Plan434} (bs : List Batch434)
    (hw : sorted434 w = true) (hp : Feasible434 p)
    (h : bs.all (batchCheck w p) = true) :
    Supports434 w (bs.flatMap Batch434.points) := by
  intro e he
  obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp he
  obtain ⟨hh,hp'⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h b hb)
  obtain ⟨hl,hm,hs⟩ := of_decide_eq_true (List.all_eq_true.mp hp' e he)
  refine ⟨hl, fun c ht => ?_⟩
  rw [← fastBase_eq w hw]
  exact hs.trans (Nat.mul_le_mul_left _ (ceiling434 ht hp hm (of_decide_eq_true hh) c))

end Rough1186
#print axioms Rough1186.batches_sound
