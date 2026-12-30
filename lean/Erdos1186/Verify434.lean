import Erdos1186.Plans434
import Erdos1186.Loads434
import Erdos1186.Correction434
import Erdos1186.Mass434

namespace Rough1186

open Column434

def checkPlan434 (p : Plan434) : Bool :=
  p.all valid && checkLoads (p.flatMap entries)

theorem checkPlan434_sound {p : Plan434} (hp : checkPlan434 p = true) : Feasible434 p :=
  ⟨(Bool.and_eq_true_iff.mp hp).1, checkLoads_sound _ (Bool.and_eq_true_iff.mp hp).2⟩

-- A correction can use any single feasible plan at any shorter length.
def checkedPoints (w : List Edge) (p : Plan434) (d : List Edge) (step : ℕ) : Bool :=
  d.all fun e =>
    let m := e.1 - e.1 % step
    decide (2 ≤ e.1 ∧ fastBase w e.1 + e.2 ≤
      10000000 * ((score434 p m + 9999999) / 10000000))

def Supports434 (w d : List Edge) : Prop :=
  ∀ e ∈ d, 2 ≤ e.1 ∧ ∀ c, Tests434 → base434 w e.1 + e.2 ≤ 10000000 * (cell e.1 c).card

theorem checkedPoints_sound {w d : List Edge} {p : Plan434} (step : ℕ)
    (hw : sorted434 w = true) (hp : Feasible434 p) (h : checkedPoints w p d step = true) :
    Supports434 w d := by
  intro e he
  obtain ⟨hl,hs⟩ := of_decide_eq_true (List.all_eq_true.mp h e he)
  refine ⟨hl, fun c ht => ?_⟩
  rw [← fastBase_eq w hw]
  exact hs.trans (Nat.mul_le_mul_left _ (ceiling434 ht hp (Nat.sub_le _ _) le_rfl c))

theorem Supports434.append {w a b : List Edge}
    (ha : Supports434 w a) (hb : Supports434 w b) : Supports434 w (a++b) :=
  fun e he => (List.mem_append.mp he).elim (ha e) (hb e)

theorem verified434 (w d : List Edge)
    (hw : ∀ p ∈ w, 0 < p.1) (htail : Feasible434 (tailPlan w))
    (hs : Supports434 w d) (hd : sorted434 d = true)
    (hn : 10^18 < 434 * units434 w d) (ht : Tests434) : 1 / 434 < delta4 :=
  mass434 w d hw (fun p hp => (hs p hp).1) (sorted434_nodup d hd)
    (base_bound ht w htail) (fun p hp c => (hs p hp).2 c ht) hn

end Rough1186
#print axioms Rough1186.verified434
