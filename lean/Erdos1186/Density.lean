import Erdos1186.Score

open Filter Finset Topology
noncomputable section
namespace Rough1186

theorem period_card : (qs 30030).card = 5760 := by
  have eq : qs 30030 = (range 30030).filter (Nat.Coprime 30030) := by
    ext q
    simp only [mem_qs, mem_filter, mem_range, Rough, Nat.coprime_comm (m := q) (n := 30030)]
    have h₀ : Nat.Coprime 30030 q → q ≠ 0 := by rintro h rfl; revert h; decide
    have h₁ : Nat.Coprime 30030 q → q ≠ 30030 := by rintro h rfl; revert h; decide
    constructor
    · rintro ⟨⟨hp,hl⟩,hr⟩
      exact ⟨lt_of_le_of_ne hl (h₁ hr.symm),hr⟩
    · rintro ⟨hl,hr⟩
      exact ⟨⟨Nat.pos_of_ne_zero (h₀ hr.symm),hl.le⟩,hr⟩
  rw [eq, ← Nat.totient_eq_card_coprime, show 30030 = 2*3*5*7*11*13 by rfl,
    Nat.totient_mul (by decide : Nat.Coprime (2*3*5*7*11) 13),
    Nat.totient_mul (by decide : Nat.Coprime (2*3*5*7) 11),
    Nat.totient_mul (by decide : Nat.Coprime (2*3*5) 7),
    Nat.totient_mul (by decide : Nat.Coprime (2*3) 5),
    Nat.totient_mul (by decide : Nat.Coprime 2 3),
    Nat.totient_prime (by decide : Nat.Prime 2), Nat.totient_prime (by decide : Nat.Prime 3),
    Nat.totient_prime (by decide : Nat.Prime 5), Nat.totient_prime (by decide : Nat.Prime 7),
    Nat.totient_prime (by decide : Nat.Prime 11), Nat.totient_prime (by decide : Nat.Prime 13)]

theorem S_extend (n h k : ℕ) (hk : k ≤ n) (hn : n ≤ h*k) :
    S n h = ∑ q ∈ qs k, tail n (h*q) := by
  symm
  apply sum_subset
  · intro q hq
    obtain ⟨⟨hp,hle⟩,hr⟩ := mem_qs.mp hq
    exact mem_qs.mpr ⟨⟨hp,hle.trans hk⟩,hr⟩
  · intro q hq hnot
    simp only [mem_qs] at hq hnot
    have hl := hn.trans (Nat.mul_le_mul_left h (show k ≤ q from le_of_not_gt fun hlt => hnot ⟨⟨hq.1.1,hlt.le⟩,hq.2⟩))
    simp [tail, Nat.sub_eq_zero_of_le hl]

-- One full period shifts the old triangle and adds an affine strip.
theorem S_shift (n h : ℕ) (hh : 0 < h) :
    S (n + h*30030) h = S n h + S (h*30030) h + 5760*n := by
  have hP : 30030 ≤ h*30030 := by omega
  have hn : n ≤ h*n := Nat.le_mul_of_pos_left n hh
  have eq : qs (n+30030) = qs 30030 ∪ (qs n).image (· + 30030) := by
    ext q
    simp only [mem_qs, mem_union, mem_image, Rough]
    constructor
    · rintro ⟨⟨hp,hl⟩,hr⟩
      by_cases hq : q ≤ 30030
      · exact Or.inl ⟨⟨hp,hq⟩,hr⟩
      refine Or.inr ⟨q-30030,⟨⟨by omega,by omega⟩,?_⟩,by omega⟩
      rw [Nat.coprime_sub_self_left (by omega)]
      exact hr
    · rintro (⟨⟨hp,hl⟩,hr⟩|⟨r,⟨⟨hp,hl⟩,hr⟩,rfl⟩)
      · exact ⟨⟨hp,by omega⟩,hr⟩
      · exact ⟨⟨by omega,by omega⟩,Nat.coprime_add_self_left.mpr hr⟩
  have dis : Disjoint (qs 30030) ((qs n).image (· + 30030)) := by
    rw [disjoint_left]
    intro q hq h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    simp only [mem_qs] at hr hq
    omega
  rw [S_extend _ _ (n+30030) (by omega) (by rw [Nat.mul_add]; omega),
    S_extend _ _ 30030 hP le_rfl, eq, sum_union dis,
    sum_image (by intro a _ b _ he; exact Nat.add_right_cancel he)]
  have shift (q : ℕ) : tail (n+h*30030) (h*(q+30030)) = tail n (h*q) := by
    rw [Nat.mul_add, tail, tail, Nat.add_sub_add_right]
  have strip (q : ℕ) (hq : q ∈ qs 30030) :
      tail (n+h*30030) (h*q) = (n:ℝ) + tail (h*30030) (h*q) := by
    rw [tail, tail, Nat.add_sub_assoc (Nat.mul_le_mul_left h (mem_qs.mp hq).1.2), Nat.cast_add]
  rw [sum_congr rfl strip, sum_add_distrib, sum_const, period_card, nsmul_eq_mul]
  simp only [shift, S, Nat.cast_ofNat]
  ring

def density (h : ℕ) : ℝ := (5760 / 30030) / (2 * h)

def err (h n : ℕ) := S n h - density h * (n:ℝ)^2

theorem err_shift (n h : ℕ) (hh : 0 < h) :
    err h (n+h*30030) = err h n + err h (h*30030) := by
  unfold err density
  rw [S_shift n h hh]
  push_cast
  field_simp
  ring

theorem linear_error (h : ℕ) (hh : 0 < h) :
    ∃ K : ℝ, ∀ n : ℕ, |err h n| ≤ K * n := by
  let d := h*30030
  let K := ∑ j ∈ range (d+1), |err h j|
  have small (j : ℕ) (hj : j ≤ d) : |err h j| ≤ K*j := by
    by_cases hz : j = 0
    · subst j
      simp [err, S, qs]
    have hK : 0 ≤ K := sum_nonneg fun _ _ => abs_nonneg _
    refine le_trans (b := K) (single_le_sum (f := fun i => |err h i|)
      (fun i _ => abs_nonneg _) (mem_range.mpr (by omega : j < d+1))) ?_
    exact le_mul_of_one_le_right hK (by exact_mod_cast (show 1 ≤ j by omega))
  refine ⟨K, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ d
    · exact small n hn
    have hd : 0 < d := by unfold d; omega
    have step : err h n = err h (n-d) + err h d := by
      simpa only [← show d = h*30030 from rfl, Nat.sub_add_cancel (by omega : d ≤ n)]
        using err_shift (n-d) h hh
    rw [step]
    refine (abs_add_le _ _).trans ((add_le_add (ih (n-d) (by omega)) (small d le_rfl)).trans_eq ?_)
    rw [← mul_add, ← Nat.cast_add, Nat.sub_add_cancel (by omega)]

theorem triangle_limit (h : ℕ) (hh : 0 < h) :
    Tendsto (fun n : ℕ => S n h / (n:ℝ)^2) atTop (𝓝 (density h)) := by
  obtain ⟨K,hK⟩ := linear_error h hh
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_div_atTop_nhds_zero_nat K)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.dist_eq, div_sub' (by positivity : (n:ℝ)^2 ≠ 0), abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)^2),
    div_le_iff₀ (by positivity)]
  convert hK n using 1
  · unfold err
    rw [mul_comm (density h)]
  · field_simp

end Rough1186
