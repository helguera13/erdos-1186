/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Local adaptation for the four-term problem. See LICENSE.md for scope.
import Erdos1186.Basic

open Filter Finset

namespace Rough1186

-- A standalone comparison with the parametric formulas in
-- google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/1186.lean.
-- This tests definitional equality without importing any open problems.
private def countK (k n : ℕ) (c : ℕ → Bool) : ℕ :=
  ((Icc 1 n ×ˢ Icc 1 n).filter fun p : ℕ × ℕ =>
    p.1 + (k - 1) * p.2 ≤ n ∧ ∀ i < k, c (p.1 + i * p.2) = c p.1).card

private noncomputable def minK (k n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ c : ℕ → Bool, countK k n c = m}

private noncomputable def coefficient (k : ℕ) : ℝ :=
  atTop.liminf (fun n : ℕ ↦ (minK k n : ℝ) / (n : ℝ)^2)

example : monoCount = countK 4 := rfl
example : minimum = minK 4 := rfl
example : delta4 = coefficient 4 := rfl

end Rough1186
