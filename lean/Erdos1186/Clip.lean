import Erdos1186.Profiles

open Finset
namespace Rough1186
namespace Clipped

-- Index a window by its right endpoint minus 35, so even left-clipped
-- windows have nonnegative indices. Distinct indices may give the same cut.
def left (L s : ℕ) := s + 35 - L

def len (L t s : ℕ) := min t (s + 35) - left L s

def price (L j : ℕ) :=
  if L = 47 ∧ j = 47 then 13 else short j

def due (L t s : ℕ) := price L (len L t s)

private def total (L t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total L t n + due L t n

private theorem eq_total (L t n : ℕ) :
    ∑ s ∈ range n, due L t s = total L t n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [sum_range_succ, ih, total]

set_option maxHeartbeats 2000000 in
private theorem score_small (L t : ℕ) (hl : Width L) (lo : 35 ≤ t) (hi : t ≤ 50) :
    ∑ s ∈ range (t + L - 69), due L t s = win L t := by
  rw [eq_total]
  obtain ⟨i, rfl⟩ : ∃ i : Fin 16, t = 35 + i.val := ⟨⟨t - 35, by omega⟩, by simp; omega⟩
  revert i
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem score_step (L t : ℕ) (hl : Width L) (ht : 50 ≤ t) :
    ∑ s ∈ range (t + 1 + L - 69), due L (t+1) s =
    (∑ s ∈ range (t + L - 69), due L t s) + price L L := by
  have hh : 35 ≤ L ∧ L ≤ 50 := by unfold Width at hl; omega
  rw [show t+1+L-69 = (L-35)+(t-34+1) by omega,
      show t+L-69 = (L-35)+(t-34) by omega,
      sum_range_add, sum_range_add (due L t), sum_range_succ', ← add_assoc]
  have first : ∀ s ∈ range (L-35), due L (t+1) s = due L t s := by
    intro s hs
    rw [mem_range] at hs
    unfold due
    congr 1
    unfold len left
    omega
  have last : ∀ s ∈ range (t-34), due L (t+1) (L-35+(s+1)) = due L t (L-35+s) := by
    intro s _
    unfold due
    congr 1
    unfold len left
    omega
  have full : len L (t+1) (L-35+0) = L := by unfold len left; omega
  rw [sum_congr rfl first, sum_congr rfl last, due, full]

theorem score (L t : ℕ) (hl : Width L) (ht : 35 ≤ t) :
    ∑ s ∈ range (t + L - 69), due L t s = win L t := by
  by_cases h : t ≤ 50
  · exact score_small L t hl ht h
  have h' : 50 ≤ t := by omega
  clear h ht
  induction t, h' using Nat.le_induction with
  | base => exact score_small L 50 hl (by decide) le_rfl
  | succ t h ih =>
    rw [score_step L t hl h, ih]
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [win, price, short] <;> omega

def receipt (L t s : ℕ) (e : Edge) : ℕ :=
  if left L s ≤ e.1 ∧ e.1 + 3*e.2 < min t (s+35) then
    1 + (if L = 47 ∧ len L t s = 47 then bonus (e.1 - left L s, e.2) else 0)
  else 0

private theorem local_bound (ht : Tests434) (L j : ℕ) (c : Colour) (hj : j ≤ 50) :
    price L j ≤ ∑ e ∈ hits j c, (1 + if L = 47 ∧ j = 47 then bonus e else 0) := by
  by_cases h : L = 47 ∧ j = 47
  · rcases h with ⟨rfl,rfl⟩
    simpa [price] using ht.2 c
  simpa [price, h] using ht.1 j hj c

private theorem per_start (ht : Tests434) (L t s : ℕ) (c : Colour) (hl : Width L) :
    due L t s ≤ ∑ e ∈ hits t c, receipt L t s e := by
  let a := left L s
  let j := len L t s
  let f : Edge → Edge := fun e => (a + e.1, e.2)
  let d : Colour := fun i => c (a + i)
  have hj : j ≤ 50 := by unfold j len left; unfold Width at hl; omega
  have fit (e : Edge) (he : e ∈ hits j d) :
      a + e.1 + 3*e.2 < min t (s+35) := by
    have hh := (mem_hits.mp he).1.2
    unfold a j len at *
    omega
  refine le_trans (local_bound ht L j d hj) (sum_le_sum_of_injOn f ?_ ?_ ?_ ?_)
  · intro x _ y _ he
    simpa [f, Prod.ext_iff] using he
  · intro e he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp he
    obtain ⟨⟨hp,_⟩,hm⟩ := mem_hits.mp hx
    exact mem_hits.mpr ⟨⟨hp, lt_of_lt_of_le (fit x hx) (min_le_left _ _)⟩, by
      intro i hi
      simpa only [d, f, add_assoc] using hm i hi⟩
  · intro e he
    have hs := fit e he
    change 1 + _ ≤ receipt L t s (left L s + e.1, e.2)
    simp [receipt, hs, a, j] at *
  · intros; exact Nat.zero_le _

private theorem basic_cap (L t : ℕ) (e : Edge) :
    (∑ s ∈ range (t + L - 69),
      if left L s ≤ e.1 ∧ e.1 + 3*e.2 < min t (s+35) then 1 else 0) ≤
      min (t + L - 69) (L - 3*e.2) := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  refine le_min (le_trans (card_filter_le _ _) (card_range _).le) ?_
  refine card_le_card_of_injOn (fun s => e.1 + L - (s + 35)) ?_ ?_ |>.trans (card_range _).le
  · intro s hs
    obtain ⟨_, hs'⟩ := mem_filter.mp hs
    apply mem_range.mpr
    change e.1 + L - (s + 35) < L - 3*e.2
    unfold left at hs'
    omega
  · intro s hs u hu he
    have h := (mem_filter.mp hs).2.1
    have g := (mem_filter.mp hu).2.1
    unfold left at h g
    dsimp only at he
    omega

-- A prescribed local start fixes the window index once the full
-- containment conditions are known. The upper bound may include indices
-- outside the set of actual full windows.
private def ticket (L i z s : ℕ) (e : Edge) : ℕ :=
  if s = e.1 + L - (35 + i) then z else 0

private theorem ticket_sum (L i z n : ℕ) (e : Edge) :
    (∑ s ∈ range n, ticket L i z s e) ≤ z := by
  unfold ticket
  rw [sum_ite_eq']
  split <;> omega

private def extra (L s : ℕ) (e : Edge) : ℕ :=
  if e.2 = 5 then ticket L 15 2 s e + ticket L 16 2 s e
  else if e.2 = 7 ∨ e.2 = 11 then ticket L 9 1 s e else 0

private theorem extras_cap (L n : ℕ) (e : Edge) :
    (∑ s ∈ range n, extra L s e) ≤ beta e.2 := by
  by_cases h : e.2 = 5
  · simp only [extra, h, ↓reduceIte, beta, sum_add_distrib]
    exact Nat.add_le_add (ticket_sum ..) (ticket_sum ..)
  by_cases k : e.2 = 7 ∨ e.2 = 11
  · simp only [extra, h, k, ↓reduceIte, beta]
    exact ticket_sum ..
  simp [extra, h, k, beta]

private theorem extra_bound (L t s : ℕ) (e : Edge) (hL : L = 47)
    (hj : len L t s = 47) :
    bonus (e.1 - left L s, e.2) ≤ extra L s e := by
  unfold bonus
  have hoff (i : ℕ) (hi : e.1 - left L s = i) (hp : 0 < i) :
      s = e.1 + L - (35+i) := by
    unfold len left at hj
    unfold left at hi
    omega
  simp only [Prod.mk.injEq]
  split
  · rename_i h
    rcases h with ⟨hi,hr⟩ | ⟨hi,hr⟩
    · simp [extra, hr, ticket, hoff 15 hi (by decide)]
    · simp [extra, hr, ticket, hoff 16 hi (by decide)]
  split
  · rename_i h
    rcases h with ⟨hi,hr⟩ | ⟨hi,hr⟩ <;> simp [extra, hr, ticket, hoff 9 hi (by decide)]
  exact Nat.zero_le _

private theorem receipt_bound (L t s : ℕ) (e : Edge) :
    receipt L t s e ≤
      (if left L s ≤ e.1 ∧ e.1 + 3*e.2 < min t (s+35) then 1 else 0) +
      (if L = 47 ∧ 47 ≤ t then extra L s e else 0) := by
  unfold receipt
  split
  · apply Nat.add_le_add_left
    split
    · rename_i h
      rw [ite_eq_left (show L = 47 ∧ 47 ≤ t by unfold len at h; omega)]
      exact extra_bound L t s e h.1 h.2
    exact Nat.zero_le _
  exact Nat.zero_le _

private theorem per_hit (L t : ℕ) (e : Edge) (ht : 35 ≤ t) :
    (∑ s ∈ range (t + L - 69), receipt L t s e) ≤ cap L t e.2 := by
  unfold cap
  split
  · refine (sum_le_sum (fun s _ => receipt_bound L t s e)).trans ?_
    rw [sum_add_distrib, sum_ite_irrel]
    refine Nat.add_le_add (basic_cap ..) ?_
    split
    · exact extras_cap ..
    simp
  · rename_i h
    have hz : ∀ s, receipt L t s e = 0 := by
      intro s
      unfold receipt
      rw [ite_eq_right]
      unfold left
      omega
    simp [hz]

end Clipped

open Clipped in
theorem clip_bound (ht : Tests434) (L t : ℕ) (c : Colour) (hl : Width L) :
    win L t ≤ ∑ e ∈ hits t c, cap L t e.2 := by
  by_cases h : 35 ≤ t
  · rw [← score L t hl h]
    refine (sum_le_sum (fun s _ => per_start ht L t s c hl)).trans ?_
    rw [sum_comm]
    exact sum_le_sum fun e _ => per_hit L t e h
  simp [win, show t-34 = 0 by omega, show t-46 = 0 by omega]

end Rough1186
#print axioms Rough1186.clip_bound
