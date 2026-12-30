import Erdos1186.Profiles

namespace Rough1186

-- A linear adjacent-key check suffices for both tail weights and corrections.
def sorted434 : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => decide (x.1 < y.1) && sorted434 (y :: xs)

private theorem ordered434 (w : List (ℕ × ℕ)) (h : sorted434 w = true) :
    (w.map Prod.fst).Pairwise (· < ·) := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [sorted434, Bool.and_eq_true, decide_eq_true_eq] at h
      have hy := ih h.2
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨?_, hy⟩
      rw [List.map_cons, List.pairwise_cons] at hy
      intro z hz
      rw [List.map_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h.1
      exact lt_trans h.1 (hy.1 z hz)

theorem sorted434_nodup (w : List (ℕ × ℕ)) (h : sorted434 w = true) :
    (w.map Prod.fst).Nodup :=
  (ordered434 w h).imp (fun h => ne_of_lt h)

-- Stop before the first inactive ramp. Every later ramp is also zero.
def fastBase : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | x :: xs, m =>
    if m ≤ 34*x.1 then 0 else x.2 * ramp47 m x.1 + fastBase xs m

theorem fastBase_eq (w : List (ℕ × ℕ)) (h : sorted434 w = true) (m : ℕ) :
    fastBase w m = base434 w m := by
  have hw := ordered434 w h
  clear h
  induction w with
  | nil => simp [fastBase, base434]
  | cons x xs ih =>
    rw [List.map_cons, List.pairwise_cons] at hw
    rw [fastBase]
    split
    · rename_i h
      have zero : ∀ p ∈ x :: xs, p.2 * ramp47 m p.1 = 0 := by
        intro p hp
        have hle : x.1 ≤ p.1 := by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact le_rfl
          exact (hw.1 _ (List.mem_map_of_mem hp)).le
        unfold ramp47
        rw [show m - 34*p.1 = 0 by omega, show m - 46*p.1 = 0 by omega]
        simp
      unfold base434
      rw [List.map_congr_left zero]
      simp
    · rw [ih hw.2]
      simp [base434]

end Rough1186
#print axioms Rough1186.fastBase_eq
#print axioms Rough1186.sorted434_nodup
