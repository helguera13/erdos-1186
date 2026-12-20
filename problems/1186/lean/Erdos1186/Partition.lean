import Erdos1186.Basic

open Finset
namespace Rough1186

def qs (n : ℕ) := (Icc 1 n).filter fun q => Nat.Coprime q 30030

@[simp] theorem mem_qs {n q : ℕ} : q ∈ qs n ↔ (0 < q ∧ q ≤ n) ∧ Rough q := by
  simp [qs, Rough, Nat.succ_le_iff]

theorem coord_inj {q b d i j : ℕ} (hq : 0 < q) (hb : b < q) (hd : d < q)
    (e : b + q*i = d + q*j) : b = d ∧ i = j := by
  have he := congrArg (· % q) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at he
  subst d
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel e)⟩

theorem lift_iff {n q b j v : ℕ} {c : Colour} (hq : 0 < q) (hb : b < q)
    (hv : Smooth v) :
    (j,v) ∈ cell (size n q b) (chain c q b) ↔
    (b + q*j + 1, q*v) ∈ globalHits n c := by
  have idn (i : ℕ) : b + q*(j + i*v) + 1 = b + q*j + 1 + i*(q*v) := by ring
  simp only [mem_cell, lt_size hq hb, globalHits, mem_filter, mem_product,
    mem_Icc, Mono, chain, idn, hv, and_true, Nat.reduceSub]
  have e : b + q*(j + 3*v) = b + q*j + 3*(q*v) := by ring
  have pos : 0 < q*v ↔ 0 < v := by simp [Nat.mul_pos_iff_of_pos_left hq]
  rw [e]
  constructor
  · rintro ⟨⟨hv0,hl⟩,hm⟩
    exact ⟨⟨⟨by omega,by omega⟩,by omega,by omega⟩,by omega,hm⟩
  · rintro ⟨h,hl,hm⟩
    exact ⟨⟨by omega,by omega⟩,hm⟩

theorem partition (n : ℕ) (c : Colour) :
    (∑ q ∈ qs n, ∑ b ∈ range q, (cell (size n q b) (chain c q b)).card) =
      monoCount n c := by
  let cells := (qs n).sigma fun q =>
    (range q).sigma fun b => cell (size n q b) (chain c q b)
  suffices cells.card = (globalHits n c).card by simpa [cells, card_sigma, monoCount]
  apply card_bij (fun x _ => (x.2.1 + x.1*x.2.2.1 + 1, x.1*x.2.2.2))
  · rintro ⟨q,b,j,v⟩ hx
    simp only [cells, mem_sigma, mem_qs, mem_range] at hx
    exact (lift_iff hx.1.1.1 hx.2.1 (mem_cell.mp hx.2.2).2).mp hx.2.2
  · rintro ⟨q,b,j,v⟩ hx ⟨r,d,i,u⟩ hy e
    simp only [cells, mem_sigma, mem_qs, mem_range, mem_cell] at hx hy
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at e
    have := rough_unique hx.1.2 hy.1.2 hx.2.2.2 hy.2.2.2 e.2
    subst r
    obtain ⟨rfl,rfl⟩ := coord_inj hx.1.1.1 hx.2.1 hy.2.1 e.1
    have := Nat.eq_of_mul_eq_mul_left hx.1.1.1 e.2
    subst u
    rfl
  · rintro ⟨a,s⟩ ha
    have hh := ha
    simp only [globalHits, mem_filter, mem_product, mem_Icc] at hh
    obtain ⟨q,v,hq,r,hv,f,eq⟩ := factor (show 0 < s from hh.1.2.1)
    have hqn : q ≤ n := (Nat.le_of_dvd hh.1.2.1 (dvd_of_mul_right_eq v eq.symm)).trans hh.1.2.2
    let b := (a-1) % q
    let j := (a-1) / q
    have hb : b < q := Nat.mod_lt _ hq
    have ea : b + q*j + 1 = a := by
      rw [show b + q*j = a-1 from Nat.mod_add_div _ _]
      omega
    refine ⟨⟨q,b,j,v⟩, ?_, Prod.ext ea eq.symm⟩
    simp only [cells, mem_sigma, mem_qs, mem_range]
    refine ⟨⟨⟨hq,hqn⟩,r⟩,hb,(lift_iff hq hb f).mpr ?_⟩
    rwa [ea, ← eq]

theorem sum_tail (n q h : ℕ) (hq : 0 < q) :
    (∑ b ∈ range q, (size n q b - h)) = n - h*q := by
  let starts := (range q).sigma fun b => range (size n q b - h)
  have mem (b j : ℕ) : (⟨b,j⟩ : Σ _ : ℕ, ℕ) ∈ starts ↔ b < q ∧ b + q*j < n - h*q := by
    simp only [starts, mem_sigma, mem_range]
    refine and_congr_right fun hb => ?_
    rw [Nat.lt_sub_iff_add_lt, lt_size hq hb, Nat.mul_add, Nat.mul_comm q h]
    omega
  suffices starts.card = (range (n - h*q)).card by simpa [starts, card_sigma]
  apply card_bij (fun x _ => x.1 + q*x.2)
  · rintro ⟨b,j⟩ hj
    exact mem_range.mpr ((mem b j).mp hj).2
  · rintro ⟨b,j⟩ hj ⟨d,i⟩ hi e
    obtain ⟨rfl,rfl⟩ := coord_inj hq ((mem b j).mp hj).1 ((mem d i).mp hi).1 e
    rfl
  · intro a ha
    refine ⟨⟨a%q,a/q⟩, (mem _ _).mpr ⟨Nat.mod_lt _ hq, ?_⟩, Nat.mod_add_div _ _⟩
    rwa [Nat.mod_add_div, ← mem_range]

end Rough1186
