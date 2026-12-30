import Erdos1186.Basic

open Filter Finset Topology
noncomputable section
namespace Rough1186

def target : ℝ := 11434918717625005790575088299334707553 /
  6958087159889679035785683120000000000000

theorem margin : 1 / 609 < target := by norm_num [target]

theorem attained (n : ℕ) : ∃ c : Colour, monoCount n c = minimum n := by
  exact Nat.sInf_mem (s := {m : ℕ | ∃ c : Colour, monoCount n c = m})
    ⟨_, fun _ => true, rfl⟩

theorem minimum_le (n : ℕ) : minimum n ≤ n^2 := by
  obtain ⟨c,hc⟩ := attained n
  rw [← hc]
  unfold monoCount globalHits
  exact (card_filter_le _ _).trans (by simp [pow_two, Nat.card_Icc])

theorem transfer {B : ℕ → ℝ} {C : ℝ}
    (bound : ∀ n c, B n ≤ (monoCount n c : ℝ))
    (lim : Tendsto (fun n : ℕ => B n / (n : ℝ)^2) atTop (𝓝 C)) :
    C ≤ delta4 := by
  rw [← lim.liminf_eq]
  apply liminf_le_liminf
  · filter_upwards with n
    obtain ⟨c,hc⟩ := attained n
    exact div_le_div_of_nonneg_right (hc ▸ bound n c : B n ≤ (minimum n : ℝ)) (by positivity)
  · exact lim.isBoundedUnder_ge
  · apply IsBoundedUnder.isCoboundedUnder_ge
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (by positivity : 0 < (n : ℝ)^2), one_mul]
    exact_mod_cast minimum_le n

theorem linear_error_transfer {C K : ℝ}
    (bound : ∀ (n : ℕ) (c : Colour), C * (n : ℝ)^2 - K*n ≤ monoCount n c) :
    C ≤ delta4 := by
  apply transfer bound
  have t := (tendsto_const_nhds (x := C) (f := atTop (α := ℕ))).sub
    (tendsto_const_div_atTop_nhds_zero_nat K)
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

end Rough1186
