import Erdos1186.Transfer

open Finset
noncomputable section
namespace Rough1186

def weight (A : ℕ → ℕ) (u : ℕ) : ℝ := (A u : ℝ) / 10000000

def baseValue : ℝ :=
  334222973901706171917364323733 / 284043659873844190320000000000000

-- Only two steps need a correction to the unrestricted window coefficient.
theorem evaluate {U : Finset ℕ} {A : ℕ → ℕ}
    (hu : ∀ u ∈ U, 0 < u) (one : 1 ∈ U) (two : 2 ∈ U)
    (a : A 1 = 2747182) (b : A 2 = 333106)
    (base : (∑ u ∈ U, weight A u * density (46*u)) = baseValue) :
    score U (weight A) density = target := by
  let diff (u : ℕ) := weight A u * long density (46*u) - weight A u * density (46*u)
  have change : (∑ u ∈ U, diff u) = ∑ u ∈ ({1,2} : Finset ℕ), diff u := by
    symm
    apply sum_subset
    · intro u h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact one
      · exact two
    · intro u h hn
      have := hu u h
      simp only [mem_insert, mem_singleton] at hn
      have hl : 94 ≤ 46*u := by omega
      simp [diff, long, tail, max_eq_right hl, Nat.sub_eq_zero_of_le hl]
  dsimp only [diff] at change
  rw [sum_sub_distrib, base, sub_eq_iff_eq_add] at change
  have js : J = {35,36,37,38,39,40,41,42,43,47,48,49,50} := by
    ext l
    simp only [J, mem_union, mem_Icc, mem_insert, mem_singleton]
    omega
  rw [score, change, js]
  norm_num [sum_insert, weight, a, b, long, tail, reach, density, baseValue, target]

def units (U : Finset ℕ) (A : ℕ → ℕ) (D : ℕ) := ∑ u ∈ U, A u * (D/u)

theorem base_of_units {U : Finset ℕ} {A : ℕ → ℕ} {D : ℕ}
    (hd : 0 < D) (support : ∀ u ∈ U, 0 < u ∧ u ∣ D)
    (check : units U A D * 5760 * 284043659873844190320000000000000 =
      334222973901706171917364323733 * D * 10000000 * 30030 * 92) :
    (∑ u ∈ U, weight A u * density (46*u)) = baseValue := by
  have e (u : ℕ) (hu : u ∈ U) :
      weight A u * density (46*u) =
        ((A u * (D/u) : ℕ) : ℝ) * (5760 / ((D : ℝ) * 10000000 * 30030 * 92)) := by
    obtain ⟨hp,hdiv⟩ := support u hu
    unfold weight density
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_div hdiv (by positivity : (u:ℝ) ≠ 0)]
    push_cast
    field_simp
    ring
  rw [sum_congr rfl e, ← sum_mul, ← Nat.cast_sum]
  change (units U A D : ℝ) * _ = _
  unfold baseValue
  have hc := congrArg (Nat.cast : ℕ → ℝ) check
  push_cast at hc
  field_simp
  linarith

def loadNat (U : Finset ℕ) (A : ℕ → ℕ) (g : Edge → ℕ) (v : ℕ) :=
  ∑ u ∈ U, ∑ e ∈ offsets 47, if e.2*u = v then A u * (8580 / g e) else 0

theorem load_of_nat {U : Finset ℕ} {A : ℕ → ℕ} {g : Edge → ℕ}
    (prices : ∀ e ∈ offsets 47, 0 < g e ∧ g e ∣ 8580)
    (v : ℕ) (check : loadNat U A g v ≤ 85800000000) :
    load U (weight A) (priceOf g) v ≤ 1 := by
  have scaled : load U (weight A) (priceOf g) v * 85800000000 = (loadNat U A g v : ℝ) := by
    unfold load loadNat
    simp only [sum_mul, Nat.cast_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun e he => ?_
    obtain ⟨hp,hd⟩ := prices e he
    split
    · rw [Nat.cast_mul, Nat.cast_div hd (by positivity : (g e:ℝ) ≠ 0)]
      unfold weight priceOf
      push_cast
      ring
    · simp
  have h : (loadNat U A g v : ℝ) ≤ 85800000000 := by exact_mod_cast check
  linarith

-- All fields involve only natural-number tests on finite data.
structure IntegerChecks (U : Finset ℕ) (A : ℕ → ℕ) (g : Edge → ℕ) : Prop where
  steps : ∀ u ∈ U, 0 < u ∧ u ∣ 30030^16
  first : 1 ∈ U
  second : 2 ∈ U
  a : A 1 = 2747182
  b : A 2 = 333106
  prices : ∀ e ∈ offsets 47, 0 < g e ∧ g e ≤ 13 ∧ g e ∣ 8580
  capacity : ∀ v ∈ products U, loadNat U A g v ≤ 85800000000
  total : units U A (30030^16) * 5760 * 284043659873844190320000000000000 =
    334222973901706171917364323733 * 30030^16 * 10000000 * 30030 * 92

theorem IntegerChecks.certificate {U : Finset ℕ} {A : ℕ → ℕ} {g : Edge → ℕ}
    (h : IntegerChecks U A g) : Certificate U A g where
  support u hu := ⟨(h.steps u hu).1,16,(h.steps u hu).2⟩
  prices e he := ⟨(h.prices e he).1,(h.prices e he).2.1⟩
  capacity v hv := load_of_nat (fun e he => ⟨(h.prices e he).1,(h.prices e he).2.2⟩)
    v (h.capacity v hv)
  evaluation := evaluate (fun u hu => (h.steps u hu).1) h.first h.second h.a h.b
    (base_of_units (by positivity) h.steps h.total)

theorem conditional_integer_bound {U : Finset ℕ} {A : ℕ → ℕ} {g : Edge → ℕ}
    (checks : IntegerChecks U A g) (short : PrefixTests) (low : PriceTests g) :
    11434918717625005790575088299334707553 /
      6958087159889679035785683120000000000000 ≤ delta4 ∧ 1 / 609 < delta4 :=
  conditional_bound checks.certificate short low

end Rough1186
