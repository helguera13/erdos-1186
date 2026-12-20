import Erdos1186.Density
import Erdos1186.Packing
import Erdos1186.Limit

open Filter Finset Topology
noncomputable section
namespace Rough1186

theorem score_div (U : Finset ℕ) (w s : ℕ → ℝ) (x : ℝ) :
    score U w s / x = score U w (fun h => s h / x) := by
  simp only [score, long, reach, div_eq_mul_inv, sum_mul, add_mul, sub_mul, mul_assoc]

theorem score_limit (U : Finset ℕ) (w : ℕ → ℝ) :
    Tendsto (fun n : ℕ => score U w (S n) / (n:ℝ)^2) atTop (𝓝 (score U w density)) := by
  simp only [score_div]
  simp only [score, long, reach]
  apply Tendsto.add
  · apply tendsto_finsetSum
    intro l hl
    have := limits hl
    exact ((triangle_limit (l-1) (by omega)).sub (triangle_limit l (by omega))).sub
      ((triangle_limit (94-1) (by decide)).sub (triangle_limit 94 (by decide)))
  · apply tendsto_finsetSum
    intro u _
    apply Tendsto.const_mul
    apply Tendsto.add
    · exact Tendsto.const_mul _ ((triangle_limit (94-1) (by decide)).sub (triangle_limit 94 (by decide)))
    · exact triangle_limit (max 94 (46*u)) (by omega)

theorem chain_transfer (U : Finset ℕ) (w : ℕ → ℝ) (p : Edge → ℝ)
    (tests : PrefixTests) (supp : Supported U w) (price : Priced p)
    (cap : ∀ v, load U w p v ≤ 1) :
    score U w density ≤ delta4 :=
  transfer (global_bound U w tests (fun m c _ => window_bound U w p supp price cap m c))
    (score_limit U w)

def products (U : Finset ℕ) :=
  (U ×ˢ offsets 47).image fun t => t.2.2 * t.1

theorem load_check {U : Finset ℕ} {w : ℕ → ℝ} {p : Edge → ℝ}
    (cap : ∀ v ∈ products U, load U w p v ≤ 1) : ∀ v, load U w p v ≤ 1 := by
  intro v
  by_cases hv : v ∈ products U
  · exact cap v hv
  suffices load U w p v = 0 by rw [this]; exact zero_le_one
  refine sum_eq_zero fun u hu => sum_eq_zero fun e he => ?_
  exact ite_eq_right (fun h => hv (mem_image.mpr ⟨(u,e),mem_product.mpr ⟨hu,he⟩,h⟩))

def PriceTests (g : Edge → ℕ) :=
  ∀ c, (hits 47 c).card ≤ 12 → ∀ e ∈ hits 47 c, g e ≤ (hits 47 c).card

def priceOf (g : Edge → ℕ) (e : Edge) : ℝ := 1 / (g e : ℝ)

theorem priced_of_tests {g : Edge → ℕ} (tests : PrefixTests)
    (hg : ∀ e ∈ offsets 47, 0 < g e ∧ g e ≤ 13) (low : PriceTests g) :
    Priced (priceOf g) := by
  apply price_from_cost
  · exact fun e he => (hg e he).1
  · intro c
    have h : 47 ∈ J := by simp [J]
    have hr : 0 < rank 47 := card_pos.mpr ⟨47,mem_filter.mpr ⟨h,le_rfl⟩⟩
    exact hr.trans_le (tests 47 h c)
  · intro c e he
    by_cases h : (hits 47 c).card ≤ 12
    · exact low c h e he
    have := (hg e (mem_offsets.mpr (mem_hits.mp he).1)).2
    omega

-- The two exclusion predicates and the arithmetic certificate are separate obligations.
structure Certificate (U : Finset ℕ) (A : ℕ → ℕ) (g : Edge → ℕ) : Prop where
  support : ∀ u ∈ U, 0 < u ∧ Smooth u
  prices : ∀ e ∈ offsets 47, 0 < g e ∧ g e ≤ 13
  capacity : ∀ v ∈ products U, load U (fun u => (A u : ℝ) / 10000000) (priceOf g) v ≤ 1
  evaluation : score U (fun u => (A u : ℝ) / 10000000) density = target

theorem conditional_bound {U : Finset ℕ} {A : ℕ → ℕ} {g : Edge → ℕ}
    (cert : Certificate U A g) (short : PrefixTests) (low : PriceTests g) :
    11434918717625005790575088299334707553 /
      6958087159889679035785683120000000000000 ≤ delta4 ∧ 1 / 609 < delta4 := by
  have supp : Supported U (fun u => (A u : ℝ) / 10000000) :=
    fun u hu => ⟨(cert.support u hu).1,(cert.support u hu).2,by positivity⟩
  have h := chain_transfer _ _ _ short supp (priced_of_tests short cert.prices low)
    (load_check cert.capacity)
  rw [cert.evaluation] at h
  exact ⟨h, margin.trans_le h⟩

end Rough1186
