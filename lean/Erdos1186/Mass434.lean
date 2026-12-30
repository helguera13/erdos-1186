import Erdos1186.Profiles
import Erdos1186.Transfer

open Filter Finset Topology
namespace Rough1186

-- Each summand is rounded down independently, after scaling by 10^18.
def units434 (w d : List (ℕ × ℕ)) : ℕ :=
  (w.map fun p => 10^18 * 37959 * p.2 / (10518633125000 * p.1)).sum +
  (d.map fun p => 10^18 * 3 * p.2 / (156406250 * (p.1-1) * p.1 * (p.1+1))).sum

namespace Mass434

def Mass (f : ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (∑ q ∈ qs n, ∑ b ∈ range q, f (size n q b)) / (n:ℝ)^2)
    atTop (𝓝 x)

variable {f g : ℕ → ℝ} {x y : ℝ}

theorem Mass.add (a : Mass f x) (b : Mass g y) : Mass (fun m => f m + g m) (x+y) := by
  unfold Mass at *
  simpa only [sum_add_distrib, add_div] using a.add b

theorem Mass.sub (a : Mass f x) (b : Mass g y) : Mass (fun m => f m - g m) (x-y) := by
  unfold Mass at *
  simpa only [sum_sub_distrib, sub_div] using a.sub b

theorem Mass.scale (a : Mass f x) (k : ℝ) : Mass (fun m => k * f m) (k*x) := by
  unfold Mass at *
  simpa only [← mul_sum, mul_div_assoc] using a.const_mul k

theorem triangle (h : ℕ) (hh : 0 < h) : Mass (fun m => tail m h) (density h) := by
  have eq (n : ℕ) : (∑ q ∈ qs n, ∑ b ∈ range q, tail (size n q b) h) = S n h := by
    refine sum_congr rfl fun q hq => ?_
    simp only [tail, ← Nat.cast_sum, sum_tail n q h (mem_qs.mp hq).1.1]
  simpa only [Mass, eq] using triangle_limit h hh

theorem ramp (u a : ℕ) (hu : 0 < u) :
    Mass (fun m => ↑(a * ramp47 m u : ℕ))
      (10000000 * (37959 * a) / (10518633125000 * (u : ℝ))) := by
  have eq : (fun m => ((a * ramp47 m u : ℕ) : ℝ)) =
      fun m => (a:ℝ) * (13 * tail m (34*u) + 4 * tail m (46*u) - 4 * tail m (43*u)) := by
    funext m
    unfold ramp47 tail
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [eq]
  have h := ((((triangle (34*u) (by omega)).scale 13).add
    ((triangle (46*u) (by omega)).scale 4)).sub
    ((triangle (43*u) (by omega)).scale 4)).scale a
  convert h using 1
  unfold density
  push_cast
  field_simp
  ring

theorem point (l a : ℕ) (hl : 2 ≤ l) :
    Mass (fun m => ↑(if l=m then a else 0 : ℕ))
      (10000000 * (3 * a) / (156406250 * ((l:ℝ)-1) * l * (l+1))) := by
  have eq : (fun m => ((if l=m then a else 0 : ℕ) : ℝ)) =
      fun m => (a:ℝ) * ((tail m (l-1) - tail m l) - (tail m l - tail m (l+1))) := by
    funext m
    change _ = _ * (reach (tail m) l - reach (tail m) (l+1))
    rw [reach_tail m l (by omega), reach_tail m (l+1) (by omega)]
    rcases lt_trichotomy l m with h|h|h
    · simp [h.ne,h.le,show l+1 ≤ m by omega]
    · simp [h]
    · simp [h.ne',not_le.mpr h,show ¬ l+1 ≤ m by omega]
  rw [eq]
  have h := (((triangle (l-1) (by omega)).sub (triangle l (by omega))).sub
    ((triangle l (by omega)).sub (triangle (l+1) (by omega)))).scale a
  convert h using 1
  unfold density
  rw [Nat.cast_sub (by omega : 1 ≤ l)]
  push_cast
  have h₁ : 1 < (l:ℝ) := by exact_mod_cast (show 1 < l by omega)
  have h₂ : (0:ℝ) < (l:ℝ)-1 := by linarith
  field_simp
  ring

-- A length profile in units of 10^-7 pays at least n units of 10^-18
-- towards the limiting coefficient.
def Covers (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ x : ℝ, Mass (fun m => ↑(f m)) x ∧ 10000000 * n ≤ 10^18 * x

theorem Covers.add {f g : ℕ → ℕ} {a b : ℕ} (hf : Covers f a) (hg : Covers g b) :
    Covers (fun m => f m + g m) (a+b) := by
  obtain ⟨x,hx,lx⟩ := hf
  obtain ⟨y,hy,ly⟩ := hg
  refine ⟨x+y, by simpa only [Nat.cast_add] using hx.add hy, ?_⟩
  rw [Nat.cast_add, mul_add, mul_add]
  exact add_le_add lx ly

theorem rounded {f : ℕ → ℕ} (a b : ℕ) (hb : 0 < b)
    (h : Mass (fun m => ↑(f m)) (10000000 * (a:ℝ) / b)) :
    Covers f (10^18 * a / b) := by
  refine ⟨_,h,?_⟩
  have ha : ((10^18*a/b : ℕ) : ℝ) * b ≤ 10^18 * (a:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (10^18*a) b
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

theorem Covers.list {α : Type} (l : List α) (f : α → ℕ → ℕ) (a : α → ℕ)
    (h : ∀ i ∈ l, Covers (f i) (a i)) :
    Covers (fun m => (l.map fun i => f i m).sum) (l.map a).sum := by
  induction l with
  | nil =>
    refine ⟨0, ?_, by simp⟩
    simp [Mass]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

def bump (d : List (ℕ × ℕ)) (m : ℕ) :=
  (d.map fun p => if p.1 = m then p.2 else 0).sum

theorem covers434 (w d : List (ℕ × ℕ)) (hw : ∀ p ∈ w, 0 < p.1) (hd : ∀ p ∈ d, 2 ≤ p.1) :
    Covers (fun m => base434 w m + bump d m) (units434 w d) := by
  apply Covers.add
  · apply Covers.list w (fun p m => p.2 * ramp47 m p.1)
    intro p hp
    have hu := hw p hp
    rw [mul_assoc (10^18)]
    apply rounded _ _ (by positivity)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using ramp p.1 p.2 hu
  · apply Covers.list d (fun p m => if p.1 = m then p.2 else 0)
    intro p hp
    have hl := hd p hp
    have : 0 < p.1 - 1 := by omega
    rw [mul_assoc (10^18)]
    apply rounded _ _ (by positivity)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ p.1),
      Nat.cast_one] using point p.1 p.2 hl

theorem bump_zero (d : List (ℕ × ℕ)) (m : ℕ) (h : m ∉ d.map Prod.fst) :
    bump d m = 0 := by
  induction d with
  | nil => simp [bump]
  | cons p d ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simpa [bump,Ne.symm h.1] using ih h.2

-- Only one correction can be active at any length.
theorem bump_bound (w d : List (ℕ × ℕ)) (nd : (d.map Prod.fst).Nodup)
    (hb : ∀ m c, base434 w m ≤ 10000000 * (cell m c).card)
    (hc : ∀ p ∈ d, ∀ c, base434 w p.1 + p.2 ≤ 10000000 * (cell p.1 c).card)
    (m : ℕ) (c : Colour) : base434 w m + bump d m ≤ 10000000 * (cell m c).card := by
  induction d with
  | nil => simpa [bump] using hb m c
  | cons p d ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [show bump (p::d) m = (if p.1=m then p.2 else 0) + bump d m by simp [bump]]
    by_cases h : p.1 = m
    · subst m
      rw [ite_eq_left rfl,bump_zero d _ nd.1,add_zero]
      exact hc p List.mem_cons_self c
    · rw [ite_eq_right h,zero_add]
      exact ih nd.2 (fun p hp => hc p (List.mem_cons_of_mem _ hp))

theorem Covers.transfer434 {f : ℕ → ℕ} {a : ℕ} (h : Covers f a)
    (hf : ∀ m c, f m ≤ 10000000 * (cell m c).card)
    (ha : 10^18 < 434 * a) : 1/434 < delta4 := by
  obtain ⟨x,hx,lx⟩ := h
  have ha' : (10:ℝ)^18 < 434 * (a:ℝ) := by exact_mod_cast ha
  have hl : (1:ℝ)/434 < (1/10000000)*x := by linarith
  refine hl.trans_le (transfer ?_ (hx.scale (1/10000000)))
  intro n c
  rw [← partition, Nat.cast_sum]
  refine sum_le_sum fun q _ => ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun b _ => ?_
  rw [one_div, inv_mul_le_iff₀ (by norm_num)]
  exact_mod_cast hf (size n q b) (chain c q b)

end Mass434

theorem mass434 (w d : List (ℕ × ℕ)) (hw : ∀ p ∈ w, 0 < p.1) (hd : ∀ p ∈ d, 2 ≤ p.1)
    (nd : (d.map Prod.fst).Nodup)
    (hb : ∀ m c, base434 w m ≤ 10000000 * (cell m c).card)
    (hc : ∀ p ∈ d, ∀ c, base434 w p.1 + p.2 ≤ 10000000 * (cell p.1 c).card)
    (hn : 10^18 < 434 * units434 w d) : 1 / 434 < delta4 :=
  (Mass434.covers434 w d hw hd).transfer434 (Mass434.bump_bound w d nd hb hc) hn

#print axioms mass434

end Rough1186
