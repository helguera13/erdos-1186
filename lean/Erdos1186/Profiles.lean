import Erdos1186.Basic

open Finset
namespace Rough1186

def short (m : ℕ) := min 9 (m-34) + min 4 (m-46)

def bonus (e : Edge) : ℕ :=
  if e = (15,5) ∨ e = (16,5) then 2 else if e = (9,7) ∨ e = (9,11) then 1 else 0

def Tests434 : Prop :=
  (∀ m : ℕ, m ≤ 50 → ∀ c : Colour, short m ≤ (hits m c).card) ∧
  (∀ c : Colour, 13 ≤ ∑ e ∈ hits 47 c, (1 + bonus e))

def Width (L : ℕ) := L=36 ∨ L=39 ∨ L=42 ∨ L=43 ∨ L=47 ∨ L=50

def win (L t : ℕ) :=
  (L-34)*(t-34) + (if 47 ≤ L then 4*(t-46) else 0) - (L-43)*(t-43)

def beta (r : ℕ) := if r=5 then 4 else if r=7 ∨ r=11 then 1 else 0

def cap (L t r : ℕ) :=
  if 35 ≤ t ∧ 3*r < min t L then
    min (t+L-69) (L-3*r) + (if L=47 ∧ 47 ≤ t then beta r else 0)
  else 0

def ramp47 (m u : ℕ) := 13*(m-34*u)+4*(m-46*u)-4*(m-43*u)

def base434 (w : List (ℕ × ℕ)) (m : ℕ) := (w.map fun p => p.2 * ramp47 m p.1).sum

end Rough1186
