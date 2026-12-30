import Erdos1186.Arithmetic

open Finset
namespace Rough1186

abbrev Word (m : ℕ) := Fin m → Bool

def readWord {m : ℕ} (x : Word m) (j : ℕ) : Bool :=
  if h : j < m then x ⟨j,h⟩ else false

-- Decidable reference semantics for future certificate checkers.
def wordHits {m : ℕ} (x : Word m) : Finset Edge :=
  (offsets m).filter fun p =>
    ∀ i < (4 : ℕ), readWord x (p.1 + i*p.2) = readWord x p.1

theorem restrict_hits (m : ℕ) (c : Colour) :
    wordHits (fun i : Fin m => c i) = hits m c := by
  classical
  ext p
  rw [wordHits, mem_filter, hits, mem_filter]
  refine and_congr_right fun hp => ?_
  have h := (mem_offsets.mp hp).2
  unfold Mono
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have := Nat.mul_le_mul_right p.2 (show i ≤ 3 by omega)
  simp only [readWord, dite_eq_left (by omega : p.1 + i*p.2 < m), dite_eq_left (by omega : p.1 < m)]

def PrefixExclusions :=
  ∀ l ∈ J, ∀ x : Word l, rank l ≤ (wordHits x).card

def OffsetExclusions (g : Edge → ℕ) :=
  ∀ x : Word 47, (wordHits x).card ≤ 12 → ∀ e ∈ wordHits x, g e ≤ (wordHits x).card

theorem prefix_tests (h : PrefixExclusions) : PrefixTests := by
  intro l hl c
  rw [← restrict_hits]
  exact h l hl _

theorem price_tests {g : Edge → ℕ} (h : OffsetExclusions g) : PriceTests g := by
  intro c
  rw [← restrict_hits]
  exact h _

theorem finite_transfer {U : Finset ℕ} {A : ℕ → ℕ} {g : Edge → ℕ}
    (checks : IntegerChecks U A g) (short : PrefixExclusions) (low : OffsetExclusions g) :
    11434918717625005790575088299334707553 /
      6958087159889679035785683120000000000000 ≤ delta4 ∧ 1 / 609 < delta4 :=
  conditional_integer_bound checks (prefix_tests short) (price_tests low)

end Rough1186
