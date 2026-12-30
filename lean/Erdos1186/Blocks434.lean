import Erdos1186.Profiles
import Erdos1186.Partition

open Finset
namespace Rough1186

noncomputable def limited (k m : ℕ) (c : Colour) :=
  (hits m c).filter fun e => e.2 ≤ k

theorem join434 (k m l : ℕ) (c : Colour) (hl : l ≤ m) (hk : l ≤ 3*k+3) :
    (hits l c).card + (limited k (m-(l-3)) (fun j => c (l-3+j))).card ≤
    (limited k m c).card := by
  let f : Edge → Edge := fun e => (l-3+e.1,e.2)
  let A := limited k (m-(l-3)) (fun j => c (l-3+j))
  have hi : Function.Injective f := by
    rintro ⟨i,r⟩ ⟨j,s⟩ e
    simpa [f] using e
  have hd : Disjoint (hits l c) (A.image f) := by
    rw [disjoint_left]
    intro x h hx
    obtain ⟨⟨j,r⟩,_,rfl⟩ := mem_image.mp hx
    have := (mem_hits.mp h).1
    simp only [f] at this
    omega
  rw [← card_image_of_injective A hi, ← card_union_of_disjoint hd]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨⟨hr,he⟩,hc⟩ := mem_hits.mp h
    exact mem_filter.mpr ⟨mem_hits.mpr ⟨⟨hr,by omega⟩,hc⟩,by omega⟩
  · obtain ⟨⟨j,r⟩,hj,rfl⟩ := mem_image.mp h
    simp only [A, limited, mem_filter, mem_hits, Mono, f, Nat.add_assoc] at hj ⊢
    exact ⟨⟨⟨hj.1.1.1,by omega⟩,hj.1.2⟩,hj.2⟩

-- Either stop at the short plateau, or take the largest available block.
def blocks434 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, k, t =>
    let takeBlock := fun L =>
      let l := min (min t (3*k+3)) L
      short l + blocks434 n k (t-(l-3))
    max (takeBlock 43) (takeBlock 50)

theorem block_bound (ht : Tests434) (n k t : ℕ) (c : Colour) :
    blocks434 n k t ≤ (limited k t c).card := by
  induction n generalizing t c with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have step (L : ℕ) (hL : L ≤ 50) :
        let l := min (min t (3*k+3)) L
        short l + blocks434 n k (t-(l-3)) ≤ (limited k t c).card := by
      intro l
      refine le_trans ?_ (join434 k t l c (by unfold l; omega) (by unfold l; omega))
      exact Nat.add_le_add (ht.1 l (by unfold l; omega) c) (ih _ _)
    exact max_le (step 43 (by decide)) (step 50 le_rfl)

def spread (f : ℕ → ℕ) (m u : ℕ) :=
  (u-m%u)*f (m/u) + (m%u)*f (m/u+1)

theorem spread_sum (f : ℕ → ℕ) (m u : ℕ) (hu : 0 < u) :
    spread f m u = ∑ b ∈ range u, f (size m u b) := by
  have hr := Nat.mod_lt m hu
  have he := Nat.mod_add_div m u
  have one (b : ℕ) (hb : b ∈ range u) :
      f (size m u b) = f (m/u) + (if b < m%u then f (m/u+1) else 0)
          - (if b < m%u then f (m/u) else 0) := by
    have h := mem_range.mp hb
    have h₁ := lt_size (n := m) (j := m/u) hu h
    have h₂ := lt_size (n := m) (j := m/u+1) hu h
    rw [Nat.mul_succ] at h₂
    have h₀ : m/u ≤ size m u b := by
      rw [size, Nat.le_div_iff_mul_le hu, Nat.mul_comm]
      omega
    split
    · rw [show size m u b = m/u+1 by omega]; omega
    · rw [show size m u b = m/u by omega]; omega
  have eq : (range u).filter (· < m%u) = range (m%u) := by
    ext x; simp; omega
  rw [sum_congr rfl one, Finset.sum_tsub_distrib]
  · rw [sum_add_distrib, ← sum_filter, ← sum_filter, eq]
    simp only [sum_const, card_range, smul_eq_mul, spread, Nat.sub_mul]
    have := Nat.mul_le_mul_right (f (m/u)) hr.le
    omega
  · intro b _
    split <;> omega

end Rough1186
