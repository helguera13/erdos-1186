import Erdos1186.Blocks434

open Finset
namespace Rough1186

def slice434 (c : Colour) (u b : ℕ) : Colour := fun j => c (b+u*j)

def cost434 (k t r : ℕ) :=
  if k ≤ 16 then (if r ≤ k then 1 else 0) else cap k t r

def value434 (k t : ℕ) :=
  if k ≤ 16 then blocks434 3 k t else win k t

def GoodCode (k : ℕ) := k ≤ 16 ∨ Width k
instance (k) : Decidable (GoodCode k) := by unfold GoodCode Width; infer_instance

def ClipClaim := ∀ L t (c : Colour), Width L → win L t ≤ ∑ e ∈ hits t c, cap L t e.2

theorem cost_mono (k s t r : ℕ) (hw : GoodCode k) (h : s ≤ t ∨ 70 ≤ t) :
    cost434 k s r ≤ cost434 k t r := by
  unfold cost434 cap
  split
  · exact le_rfl
  next hk =>
    split
    · next hs =>
        by_cases hr : 3*r < t
        · rw [ite_eq_left (by omega : 35 ≤ t ∧ 3*r < min t k)]
          apply Nat.add_le_add
          · omega
          · split_ifs <;> omega
        · have : k ≤ 50 := by unfold GoodCode Width at hw; omega
          -- A saturated bound is used only for the six admissible widths.
          omega
    · exact Nat.zero_le _

theorem sub_bound (ht : Tests434) (hc : ClipClaim) (k t T : ℕ)
    (hk : GoodCode k) (hT : t ≤ T ∨ 70 ≤ T) (c : Colour) :
    value434 k t ≤ ∑ e ∈ hits t c, cost434 k T e.2 := by
  by_cases h : k ≤ 16
  · simp only [value434, cost434, h, ite_true, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact block_bound ht _ _ _ _
  · rw [value434, ite_eq_right h]
    refine (hc _ _ _ (hk.resolve_left h)).trans (sum_le_sum fun e _ => ?_)
    simpa only [cost434, ite_eq_right h] using cost_mono k t T e.2 hk hT

theorem spread_win47 (m u : ℕ) (hu : 0 < u) :
    spread (value434 47) m u = ramp47 m u := by
  rw [spread_sum _ _ _ hu]
  have hw (t : ℕ) : value434 47 t = 13*(t-34)+4*(t-46)-4*(t-43) := rfl
  simp only [hw]
  rw [Finset.sum_tsub_distrib]
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_tail _ _ _ hu,
      sum_tail _ _ _ hu, sum_tail _ _ _ hu]
    rfl
  · intro b _; omega

-- The cap is paid once per product. The lift remembers the residue in its start.
def receipt (u k T v : ℕ) :=
  if v % u = 0 ∧ v/u ≤ 16 then cost434 k T (v/u) else 0

theorem stride_bound (ht : Tests434) (hc : ClipClaim) (k u T m n : ℕ) (c : Colour)
    (hk : GoodCode k) (hu : 0 < u) (hs : Smooth u) (hm : m ≤ n)
    (hT : m ≤ T*u ∨ 70 ≤ T) :
    spread (value434 k) m u ≤ ∑ e ∈ cell n c, receipt u k T e.2 := by
  let A := (range u).sigma fun b =>
    (hits (size m u b) (slice434 c u b)).filter fun e => e.2 ≤ 16
  let f : (Σ _ : ℕ, Edge) → Edge := fun x => (x.1 + u*x.2.1, u*x.2.2)
  have hi : Set.InjOn f A := by
    rintro ⟨b,i,r⟩ hx ⟨d,j,s⟩ hy e
    simp only [A, mem_coe, mem_sigma, mem_range] at hx hy
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := coord_inj hu hx.1 hy.1 e.1
    rw [Nat.eq_of_mul_eq_mul_left hu e.2]
  have sub : A.image f ⊆ cell n c := by
    intro x h
    obtain ⟨⟨b,i,r⟩,hx,rfl⟩ := mem_image.mp h
    simp only [A, mem_sigma, mem_range, mem_filter, mem_hits] at hx
    obtain ⟨hb,⟨⟨hr,he⟩,hcol⟩,hle⟩ := hx
    refine mem_cell.mpr ⟨⟨⟨Nat.mul_pos hu hr,?_⟩,?_⟩,smooth_mul hs (small_smooth hr hle)⟩
    · have hlt := (lt_size hu hb).mp he
      simp only [f]
      convert hlt.trans_le hm using 1
      ring
    · intro a ha
      change c (b+u*i+a*(u*r)) = c (b+u*i)
      rw [show b+u*i+a*(u*r) = b+u*(i+a*r) by ring]
      exact hcol a ha
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  rw [sum_image hi, spread_sum _ _ _ hu]
  unfold A
  rw [sum_sigma]
  refine sum_le_sum fun b hb => ?_
  have hb' := mem_range.mp hb
  have st : size m u b ≤ T ∨ 70 ≤ T := by
    rcases hT with h|h
    · left; by_contra! h'
      have := (lt_size hu hb').mp h'
      rw [Nat.mul_comm u T] at this
      omega
    · exact Or.inr h
  refine (sub_bound ht hc _ _ _ hk st (slice434 c u b)).trans ?_
  rw [← sum_subset (filter_subset (fun e : Edge => e.2 ≤ 16) _) ?_]
  · apply sum_le_sum
    intro e he
    have := (mem_filter.mp he).2
    simp only [f, receipt, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hu, this, and_self, ite_true]
    exact le_rfl
  · intro e he h
    have hr : 16 < e.2 := by simp [he] at h; omega
    have hwidth : k ≤ 50 := by unfold GoodCode Width at hk; omega
    simp only [cost434, cap]
    split_ifs <;> omega

end Rough1186
