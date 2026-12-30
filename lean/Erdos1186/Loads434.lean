import Erdos1186.Basic

namespace Rough1186

namespace Loads434

abbrev Loads := List (ℕ × ℕ)

-- A bounded number of radix splits suffices. Distinct products need
-- not be separated: we charge their entire bucket in a terminal node.
def side (bit key : ℕ) := Nat.beq (Nat.land (Nat.mul key 40503) (Nat.add (Nat.div bit 1024) (Nat.mod (Nat.mul bit 1024) 1048576))) 0

def divide (bit : ℕ) (s : Bool) : Loads → Loads
  | [] => []
  | x :: xs =>
    bif side bit x.1 == s then x :: divide bit s xs
    else divide bit s xs

def total : Loads → ℕ
  | [] => 0
  | x :: xs => Nat.add x.2 (total xs)

def radix : ℕ → ℕ → Loads → Bool
  | 0, _, xs => Nat.ble (total xs) 10000000
  | t+1,b,xs => Nat.ble (total xs) 10000000 ||
      (radix t (Nat.add b b) (divide b true xs) && radix t (Nat.add b b) (divide b false xs))

theorem split {t b : ℕ} {xs : Loads}
    (hl : radix t (Nat.add b b) (divide b true xs) = true)
    (hr : radix t (Nat.add b b) (divide b false xs) = true) :
    radix (t+1) b xs = true := by
  simp only [radix,hl,hr,Bool.and_true,Bool.or_true]

def atProduct (v : ℕ) (xs : Loads) :=
  (xs.map fun p => if p.1 = v then p.2 else 0).sum

theorem atProduct_le (v : ℕ) (xs : Loads) : atProduct v xs ≤ total xs := by
  induction xs with
  | nil => simp [atProduct,total]
  | cons x xs ih =>
    simp only [atProduct,List.map_cons,List.sum_cons,total]
    exact Nat.add_le_add (by split <;> omega) ih

theorem divide_eq (v b : ℕ) (xs : Loads) :
    atProduct v xs = atProduct v (divide b (side b v) xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : side b x.1 = side b v
    · simp [divide,h,atProduct] at *
      exact ih
    · have h' : x.1 ≠ v := fun e => h (congrArg (side b) e)
      simp [divide,h,h',atProduct] at *
      exact ih

theorem sound (v t b : ℕ) (xs : Loads) (h : radix t b xs = true) :
    atProduct v xs ≤ 10000000 := by
  induction t generalizing b xs with
  | zero =>
    simp only [radix,Nat.ble_eq] at h
    exact Nat.le_trans (atProduct_le v xs) h
  | succ t ih =>
    simp only [radix,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at h
    rcases h with h | ⟨hl,hr⟩
    · exact Nat.le_trans (atProduct_le v xs) h
    · rw [divide_eq v b xs]
      cases side b v
      · exact ih _ _ hr
      · exact ih _ _ hl

end Loads434

def checkLoads (xs : List (ℕ × ℕ)) : Bool := Loads434.radix 20 1 xs

theorem checkLoads_sound (xs : List (ℕ × ℕ)) (h : checkLoads xs = true) (v : ℕ) :
    (xs.map fun p => if p.1 = v then p.2 else 0).sum ≤ 10000000 :=
  Loads434.sound v 20 1 xs h

-- Capacity equality is accepted, even when distinct products collectively
-- exceed the budget. A one-unit overload on any product must be rejected.
example : checkLoads [(2,7000000),(3,10000000),(2,3000000)] = true := by decide +kernel
example : checkLoads [(2,7000000),(3,10000000),(2,3000001)] = false := by decide +kernel

#print axioms checkLoads_sound

end Rough1186
