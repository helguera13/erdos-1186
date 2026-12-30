import Erdos1186.Partition

open Finset
noncomputable section
namespace Rough1186

def J : Finset ℕ := Icc 35 43 ∪ Icc 47 50

theorem limits {l : ℕ} (hl : l ∈ J) : 2 ≤ l ∧ l ≤ 50 := by
  simp only [J, mem_union, mem_Icc] at hl
  omega

def rank (m : ℕ) := (J.filter (· ≤ m)).card

def PrefixTests := ∀ l ∈ J, ∀ c : Colour, rank l ≤ (hits l c).card

theorem prefix_bound (tests : PrefixTests) (m : ℕ) (c : Colour) :
    rank m ≤ (cell m c).card := by
  let A := J.filter (· ≤ m)
  by_cases ha : A.Nonempty
  · let l := A.max' ha
    obtain ⟨hl, hm⟩ := mem_filter.mp (A.max'_mem ha)
    have h : rank m ≤ rank l := by
      apply card_le_card
      exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, le_max' A i hi⟩
    refine h.trans ((tests l hl c).trans (card_le_card ?_))
    intro p hp
    obtain ⟨⟨hv,he⟩,hc⟩ := mem_hits.mp hp
    have := limits hl
    exact mem_cell.mpr ⟨⟨⟨hv,by omega⟩,hc⟩,small_smooth hv (by omega)⟩
  · change A.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp ha]

def tail (m h : ℕ) : ℝ := ↑(m-h : ℕ)
def reach (s : ℕ → ℝ) (l : ℕ) := s (l-1) - s l
def long (s : ℕ → ℝ) (h : ℕ) := tail 94 h * reach s 94 + s (max 94 h)

def score (U : Finset ℕ) (w s : ℕ → ℝ) :=
  (∑ l ∈ J, (reach s l - reach s 94)) + ∑ u ∈ U, w u * long s (46*u)

theorem reach_tail (m l : ℕ) (hl : 0 < l) :
    reach (tail m) l = if l ≤ m then 1 else 0 := by
  unfold reach tail
  split
  · rw [show m - (l-1) = m-l+1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  · rw [show m - (l-1) = 0 by omega, show m-l = 0 by omega]
    simp

theorem score_short (U : Finset ℕ) (w : ℕ → ℝ) {m : ℕ} (hm : m < 94) :
    score U w (tail m) = rank m := by
  have g (h : ℕ) : long (tail m) h = 0 := by
    rw [long, reach_tail _ _ (by decide), ite_eq_right (by omega), mul_zero, zero_add]
    simp [tail, show m - max 94 h = 0 by omega]
  simp only [score, g, mul_zero, sum_const_zero, add_zero, reach_tail m 94 (by decide),
    ite_eq_right (by omega : ¬94 ≤ m), sub_zero]
  calc
    _ = ∑ l ∈ J, if l ≤ m then (1:ℝ) else 0 :=
      sum_congr rfl fun l hl => reach_tail _ _ (by have := limits hl; omega)
    _ = _ := by rw [← sum_filter]; simp [rank]

theorem score_long (U : Finset ℕ) (w : ℕ → ℝ) {m : ℕ} (hm : 94 ≤ m) :
    score U w (tail m) = ∑ u ∈ U, w u * tail m (46*u) := by
  have f (l : ℕ) (hl : l ∈ J) : reach (tail m) l - reach (tail m) 94 = 0 := by
    have := limits hl
    rw [reach_tail _ l (by omega), reach_tail _ 94 (by decide), ite_eq_left (by omega),
      ite_eq_left hm, sub_self]
  have g (h : ℕ) : long (tail m) h = tail m h := by
    rw [long, reach_tail _ _ (by decide), ite_eq_left hm, mul_one]
    unfold tail
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [score, sum_eq_zero f, zero_add]
  simp only [g]

theorem score_sum {α : Type} (A : Finset α) (U : Finset ℕ) (w : ℕ → ℝ) (s : α → ℕ → ℝ) :
    (∑ a ∈ A, score U w (s a)) = score U w (fun h => ∑ a ∈ A, s a h) := by
  unfold score long reach
  rw [sum_add_distrib, sum_comm, sum_comm (s := A) (t := U)]
  simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib]

def S (n h : ℕ) : ℝ := ∑ q ∈ qs n, tail n (h*q)

theorem global_bound (U : Finset ℕ) (w : ℕ → ℝ) (tests : PrefixTests)
    (windows : ∀ m c, 94 ≤ m → (∑ u ∈ U, w u * tail m (46*u)) ≤ (cell m c).card)
    (n : ℕ) (c : Colour) : score U w (S n) ≤ monoCount n c := by
  rw [← partition, Nat.cast_sum]
  unfold S
  rw [← score_sum _ _ _ (fun q h => tail n (h*q))]
  refine sum_le_sum fun q hq => ?_
  have e : (fun h => tail n (h*q)) = fun h => ∑ b ∈ range q, tail (size n q b) h := by
    funext h
    simp only [tail, ← Nat.cast_sum, sum_tail n q h (mem_qs.mp hq).1.1]
  rw [e, ← score_sum _ _ _ (fun b => tail (size n q b)), Nat.cast_sum]
  refine sum_le_sum fun b _ => ?_
  rcases lt_or_ge (size n q b) 94 with h|h
  · rw [score_short _ _ h]
    exact_mod_cast prefix_bound tests _ _
  · rw [score_long _ _ h]
    exact windows _ _ h

end Rough1186
