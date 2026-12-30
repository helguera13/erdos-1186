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
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset Filter
namespace Rough1186

abbrev Colour := ℕ → Bool
abbrev Edge := ℕ × ℕ

-- One-based interface matching Formal Conjectures, ErdosProblems/1186.
def globalHits (n : ℕ) (c : Colour) : Finset Edge :=
  ((Icc 1 n ×ˢ Icc 1 n).filter fun p : Edge =>
    p.1 + (4 - 1) * p.2 ≤ n ∧ ∀ i < (4 : ℕ), c (p.1 + i * p.2) = c p.1)

def monoCount (n : ℕ) (c : Colour) := (globalHits n c).card

noncomputable def minimum (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ c : Colour, monoCount n c = m}

noncomputable def delta4 : ℝ :=
  atTop.liminf (fun n : ℕ ↦ (minimum n : ℝ) / (n : ℝ) ^ 2)

def Rough (q : ℕ) := Nat.Coprime q 30030
def Smooth (v : ℕ) := ∃ k : ℕ, v ∣ 30030 ^ k

theorem smooth_mul {u v : ℕ} (hu : Smooth u) (hv : Smooth v) : Smooth (u*v) := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  exact ⟨i+j, pow_add (30030 : ℕ) i j ▸ Nat.mul_dvd_mul hi hj⟩

theorem small_smooth {v : ℕ} (hv : 0 < v) (hle : v ≤ 16) : Smooth v := by
  have h : ∀ i : Fin 17, 0 < i.val → i.val ∣ 30030 ^ 4 := by decide
  exact ⟨4, h ⟨v, by omega⟩ hv⟩

theorem factor {s : ℕ} (hs : 0 < s) :
    ∃ q v, 0 < q ∧ Rough q ∧ 0 < v ∧ Smooth v ∧ s = q*v := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hr : Rough s
    · exact ⟨s, 1, hs, hr, by decide, ⟨0, by simp⟩, by simp⟩
    let d := s.gcd 30030
    have hd : 1 < d := by
      have : 0 < d := Nat.gcd_pos_of_pos_left _ hs
      have : d ≠ 1 := hr
      omega
    obtain ⟨t, ht⟩ := (show d ∣ s from Nat.gcd_dvd_left _ _)
    have ht0 : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hs : 0 < d*t)
    have hts : t < s := by
      calc
        t = 1*t := by simp
        _ < d*t := Nat.mul_lt_mul_of_pos_right hd ht0
        _ = s := ht.symm
    obtain ⟨q,v,hq,r,hv,f,e⟩ := ih t hts ht0
    exact ⟨q, v*d, hq, r, Nat.mul_pos hv (by omega),
      smooth_mul f ⟨1, by rw [pow_one]; exact Nat.gcd_dvd_right _ _⟩,
      by rw [ht, e]; ring⟩

theorem rough_dvd {q r v : ℕ} (hr : Rough q) (hv : Smooth v) (h : q ∣ r*v) : q ∣ r := by
  obtain ⟨k,hk⟩ := hv
  exact (Nat.Coprime.of_dvd_right hk (Nat.Coprime.pow_right k hr)).dvd_of_dvd_mul_right h

theorem rough_unique {q r u v : ℕ} (hq : Rough q) (hr : Rough r)
    (hu : Smooth u) (hv : Smooth v) (h : q*u = r*v) : q = r :=
  Nat.dvd_antisymm (rough_dvd hq hv (h ▸ dvd_mul_right q u))
    (rough_dvd hr hu (h.symm ▸ dvd_mul_right r v))

-- Chain coordinates and offsets are zero-based.
def size (n q b : ℕ) := (n + q - (b+1)) / q

theorem lt_size {n q b j : ℕ} (hq : 0 < q) (hb : b < q) :
    j < size n q b ↔ b + q*j < n := by
  rw [size, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hq, Nat.mul_comm, Nat.mul_succ]
  omega

def chain (c : Colour) (q b : ℕ) : Colour := fun j => c (b + q*j + 1)

def offsets (m : ℕ) : Finset Edge :=
  ((range m ×ˢ range m).filter fun p => 0 < p.2 ∧ p.1 + 3*p.2 < m)

def Mono (c : Colour) (p : Edge) := ∀ i < (4 : ℕ), c (p.1 + i*p.2) = c p.1

open scoped Classical in
noncomputable def hits (m : ℕ) (c : Colour) := (offsets m).filter (Mono c)

open scoped Classical in
noncomputable def cell (m : ℕ) (c : Colour) := (hits m c).filter fun p => Smooth p.2

@[simp] theorem mem_offsets {m : ℕ} {p : Edge} :
    p ∈ offsets m ↔ 0 < p.2 ∧ p.1 + 3*p.2 < m := by
  simp only [offsets, mem_filter, mem_product, mem_range]
  omega

@[simp] theorem mem_hits {m : ℕ} {p : Edge} {c : Colour} :
    p ∈ hits m c ↔ (0 < p.2 ∧ p.1 + 3*p.2 < m) ∧ Mono c p := by
  simp [hits]

@[simp] theorem mem_cell {m : ℕ} {p : Edge} {c : Colour} :
    p ∈ cell m c ↔ ((0 < p.2 ∧ p.1 + 3*p.2 < m) ∧ Mono c p) ∧ Smooth p.2 := by
  simp [cell]

end Rough1186
