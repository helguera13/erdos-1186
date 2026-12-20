import Erdos1186.Score

open Finset
noncomputable section
namespace Rough1186

def window (c : Colour) (a u : ℕ) : Colour := fun i => c (a + i*u)
def liftEdge (u : ℕ) (p : Edge) (a : ℕ) : Edge := (a + p.1*u, p.2*u)

theorem lift_window {m a u : ℕ} {c : Colour} {p : Edge}
    (hu : 0 < u) (su : Smooth u) (ha : a < m - 46*u)
    (hp : p ∈ hits 47 (window c a u)) :
    liftEdge u p a ∈ cell m c := by
  obtain ⟨⟨hr,he⟩,hc⟩ := mem_hits.mp hp
  have he' := Nat.mul_le_mul_right u (show p.1 + 3*p.2 ≤ 46 by omega)
  rw [Nat.add_mul, Nat.mul_assoc] at he'
  apply mem_cell.mpr
  refine ⟨⟨⟨Nat.mul_pos hr hu, ?_⟩, ?_⟩,smooth_mul (small_smooth hr (by omega)) su⟩
  · simp only [liftEdge]
    omega
  · intro i hi
    have := hc i hi
    simp only [window, Nat.add_mul, Nat.mul_assoc, ← Nat.add_assoc] at this
    exact this

def Priced (p : Edge → ℝ) :=
  (∀ e ∈ offsets 47, 0 ≤ p e) ∧ (∀ c, 1 ≤ ∑ e ∈ hits 47 c, p e)

def load (U : Finset ℕ) (w : ℕ → ℝ) (p : Edge → ℝ) (v : ℕ) :=
  ∑ u ∈ U, ∑ e ∈ offsets 47, if e.2*u = v then w u * p e else 0

def Supported (U : Finset ℕ) (w : ℕ → ℝ) :=
  ∀ u ∈ U, 0 < u ∧ Smooth u ∧ 0 ≤ w u

theorem multiplicity (m u : ℕ) (c : Colour) (e : Edge) (hu : 0 < u) (su : Smooth u)
    (z : ℝ) (hz : 0 ≤ z) :
    (∑ a ∈ range (m - 46*u), if e ∈ hits 47 (window c a u) then z else 0) ≤
    ∑ x ∈ cell m c, if e.2*u = x.2 then z else 0 := by
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hz
  apply card_le_card_of_injOn (liftEdge u e)
  · intro a ha
    obtain ⟨ham,he⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨lift_window hu su (mem_range.mp ham) he, rfl⟩
  · intro a _ b _ he
    exact Nat.add_right_cancel (congrArg Prod.fst he : a + e.1*u = b + e.1*u)

theorem window_bound (U : Finset ℕ) (w : ℕ → ℝ) (p : Edge → ℝ)
    (supp : Supported U w) (price : Priced p) (cap : ∀ v, load U w p v ≤ 1)
    (m : ℕ) (c : Colour) :
    (∑ u ∈ U, w u * tail m (46*u)) ≤ (cell m c).card := by
  classical
  calc
    _ ≤ ∑ u ∈ U, ∑ e ∈ offsets 47, ∑ x ∈ cell m c,
        if e.2*u = x.2 then w u * p e else 0 := by
      refine sum_le_sum fun u hu => ?_
      obtain ⟨pos,su,hw⟩ := supp u hu
      calc
        _ = ∑ _a ∈ range (m - 46*u), w u := by simp [tail, mul_comm]
        _ ≤ ∑ a ∈ range (m - 46*u), ∑ e ∈ offsets 47,
            if e ∈ hits 47 (window c a u) then w u * p e else 0 := by
          refine sum_le_sum fun a _ => ?_
          rw [← sum_filter, ← mul_sum]
          have eq : (offsets 47).filter (· ∈ hits 47 (window c a u)) =
              hits 47 (window c a u) := by ext; simp
          rw [eq]
          exact le_mul_of_one_le_right hw (price.2 _)
        _ ≤ _ := by
          rw [sum_comm]
          exact sum_le_sum fun e he => multiplicity m u c e pos su _ (mul_nonneg hw (price.1 e he))
    _ = ∑ x ∈ cell m c, load U w p x.2 := by
      unfold load
      rw [sum_comm (s := cell m c)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _x ∈ cell m c, (1 : ℝ) := sum_le_sum fun x _ => cap x.2
    _ = _ := by simp

theorem price_from_cost (g : Edge → ℕ)
    (positive : ∀ e ∈ offsets 47, 0 < g e)
    (nonempty : ∀ c, 0 < (hits 47 c).card)
    (cost : ∀ c, ∀ e ∈ hits 47 c, g e ≤ (hits 47 c).card) :
    Priced (fun e => 1 / (g e : ℝ)) := by
  refine ⟨fun _ _ => by positivity, fun c => ?_⟩
  have ht : 0 < ((hits 47 c).card : ℝ) := by exact_mod_cast nonempty c
  calc
    (1 : ℝ) = ∑ _e ∈ hits 47 c, 1 / ((hits 47 c).card : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one_div, div_self ht.ne']
    _ ≤ _ := by
      refine sum_le_sum fun e he => one_div_le_one_div_of_le ?_ (Nat.cast_le.mpr (cost c e he))
      exact_mod_cast positive e (mem_offsets.mpr (mem_hits.mp he).1)

end Rough1186
