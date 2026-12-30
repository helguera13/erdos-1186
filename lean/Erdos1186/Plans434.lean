import Erdos1186.Strides434
import Erdos1186.Clip

open Finset
namespace Rough1186

structure Column434 where
  u : ℕ
  k : ℕ
  T : ℕ
  a : ℕ

abbrev Plan434 := List Column434

namespace Column434

def valid (x : Column434) : Bool :=
  decide (0 < x.u ∧ x.u ∣ 30030^16 ∧ GoodCode x.k)

def weight (x : Column434) (m : ℕ) :=
  let n := if 70 ≤ x.T then m else min m (x.T*x.u)
  x.a * (if x.k = 47 then ramp47 n x.u else spread (value434 x.k) n x.u)

def entries (x : Column434) : List Edge :=
  (List.range 16).map fun i => (x.u*(i+1),x.a*cost434 x.k x.T (i+1))

def entrySum (xs : List Edge) (v : ℕ) :=
  (xs.map fun p => if p.1 = v then p.2 else 0).sum

theorem covers (x : Column434) (v : ℕ) (hv : 0 < v) :
    x.a * receipt x.u x.k x.T v ≤ entrySum x.entries v := by
  unfold receipt
  split
  next h =>
    have e : x.u * (v/x.u) = v := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1)
    have ht : 0 < v/x.u := Nat.pos_of_mul_pos_left (show 0 < x.u * (v/x.u) by rw [e]; exact hv)
    unfold entrySum
    apply List.single_le_sum (fun _ _ => Nat.zero_le _)
    apply List.mem_map.mpr
    refine ⟨(v,x.a * cost434 x.k x.T (v/x.u)),?_,ite_eq_left rfl⟩
    apply List.mem_map.mpr
    refine ⟨v/x.u-1,List.mem_range.mpr (by omega),?_⟩
    simp [Nat.sub_add_cancel ht,e]
  · simp

theorem bound (ht : Tests434) (x : Column434) (hx : x.valid = true) (m : ℕ) (c : Colour) :
    x.weight m ≤ ∑ e ∈ cell m c, entrySum x.entries e.2 := by
  obtain ⟨hu,hs,hk⟩ := of_decide_eq_true hx
  let n := if 70 ≤ x.T then m else min m (x.T*x.u)
  have h := stride_bound ht (clip_bound ht) x.k x.u x.T n m c hk hu ⟨16,hs⟩
    (by unfold n; split <;> omega) (by unfold n; split <;> omega)
  have eq : x.weight m = x.a * spread (value434 x.k) n x.u := by
    change x.a * (if x.k = 47 then ramp47 n x.u else _) = _
    split
    next e => rw [e,spread_win47 _ _ hu]
    · rfl
  rw [eq]
  apply le_trans (Nat.mul_le_mul_left x.a h)
  rw [mul_sum]
  exact sum_le_sum fun e he => covers _ _ (mem_cell.mp he).1.1.1

end Column434

open Column434
def score434 (p : Plan434) (m : ℕ) := (p.map fun x => x.weight m).sum

theorem plan_charge (ht : Tests434) (p : Plan434) (hp : p.all valid = true) (m : ℕ) (c : Colour) :
    score434 p m ≤ ∑ e ∈ cell m c, entrySum (p.flatMap entries) e.2 := by
  induction p with
  | nil => simp [score434,entrySum]
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    simpa only [score434,List.map_cons,List.sum_cons,List.flatMap_cons,entrySum,
      List.map_append,List.sum_append,sum_add_distrib] using Nat.add_le_add (x.bound ht hp.1 m c) (ih hp.2)

def Feasible434 (p : Plan434) : Prop :=
  p.all valid = true ∧ ∀ v, entrySum (p.flatMap entries) v ≤ 10000000

theorem plan_bound (ht : Tests434) {p : Plan434} (hp : Feasible434 p) (m : ℕ) (c : Colour) :
    score434 p m ≤ 10000000 * (cell m c).card := by
  refine (plan_charge ht p hp.1 m c).trans ((sum_le_sum (fun e _ => hp.2 e.2)).trans ?_)
  simp [mul_comm]

def tailPlan (w : List Edge) : Plan434 := w.map fun p => ⟨p.1,47,70,p.2⟩

theorem base_bound (ht : Tests434) (w : List Edge) (hw : Feasible434 (tailPlan w)) (m : ℕ)
    (c : Colour) : base434 w m ≤ 10000000 * (cell m c).card := by
  simpa [score434,tailPlan,base434,weight,Function.comp_def] using plan_bound ht hw m c

theorem ceiling434 (ht : Tests434) {p : Plan434} (hp : Feasible434 p)
    {m n h : ℕ} (hm : m ≤ n) (hh : h ≤ (score434 p m + 9999999) / 10000000)
    (c : Colour) : h ≤ (cell n c).card := by
  have sub : cell m c ⊆ cell n c := by
    intro e he
    obtain ⟨⟨⟨hr,he⟩,hc⟩,hs⟩ := mem_cell.mp he
    exact mem_cell.mpr ⟨⟨⟨hr,he.trans_le hm⟩,hc⟩,hs⟩
  have := plan_bound ht hp m c
  apply le_trans _ (card_le_card sub)
  omega

end Rough1186
#print axioms Rough1186.ceiling434
#print axioms Rough1186.base_bound
