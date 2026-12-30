import Erdos1186.Search434

open Finset
namespace Rough1186.Fast434
open Search434 (Rep Good enough rep_zero rep_first persist extra extra_le mono4)
set_option maxHeartbeats 250000

-- Each bit at position 6d is worth one modulo 63. Removing the
-- highest bit preserves the remaining witnesses and costs at most one.
theorem mod63_le (x : ℕ) (s : Finset Edge)
    (h : ∀ i, x.testBit i → ∃ e ∈ s, 6*e.2 = i) : x % 63 ≤ s.card := by
  induction x using Nat.strong_induction_on generalizing s with
  | h x ih =>
    by_cases hz : x = 0
    · simp [hz]
    obtain ⟨e,he,ei⟩ := h _ (Nat.testBit_log2 hz)
    have hpow : 2^x.log2 % 63 = 1 := by
      rw [← ei, pow_mul, Nat.pow_mod, show 2^6 % 63 = (1:ℕ) by decide, one_pow]
      decide
    have low := Nat.log2_self_le hz
    have high := Nat.lt_log2_self (n:=x)
    rw [pow_succ] at high
    have hd : x / 2^x.log2 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have decomp := Nat.mod_add_div x (2^x.log2)
    rw [hd,mul_one] at decomp
    have lt : x % 2^x.log2 < x := by omega
    have sub : x % 2^x.log2 % 63 ≤ (s.erase e).card := by
      apply ih _ lt
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      obtain ⟨e',he',ej⟩ := h i hi.2
      refine ⟨e',mem_erase.mpr ⟨?_,he'⟩,ej⟩
      rintro rfl
      omega
    have hrem := Nat.add_mod (x % 2^x.log2) (2^x.log2) 63
    rw [decomp,hpow] at hrem
    have := card_erase_lt_of_mem he
    omega

def modPay (x y z : ℕ) := (x &&& y &&& z) % 63

theorem new_hits {c : Colour} {n x y z : ℕ} {b : Bool} (hb : c n = b)
    (hx : Rep c n b 6 x) (hy : Rep c n b 3 y) (hz : Rep c n b 2 z) :
    (hits n c).card + modPay x y z ≤ (hits (n+1) c).card := by
  rw [← card_sdiff_add_card_eq_card (persist c (Nat.le_succ n)), add_comm]
  apply Nat.add_le_add_right
  unfold modPay
  apply mod63_le
  intro i hi
  simp only [Nat.testBit_and, Bool.and_eq_true] at hi
  obtain ⟨d,hp,hn,ed,hd⟩ := hx _ hi.1.1
  obtain ⟨j,_,_,ej,hj⟩ := hy _ hi.1.2
  obtain ⟨k,_,_,ek,hk⟩ := hz _ hi.2
  refine ⟨(n-3*d,d), mem_sdiff.mpr ⟨mem_hits.mpr ⟨⟨hp,?_⟩,?_⟩,?_⟩,ed⟩
  · dsimp; omega
  · exact mono4 (b:=b) (by rwa [show 3*d=k by omega])
      (by rwa [show n-3*d+d=n-j by omega]) (by rwa [show n-3*d+2*d=n-d by omega])
      (by rwa [show n-3*d+3*d=n by omega])
  · intro hm
    have := (mem_hits.mp hm).1.2
    dsimp at this
    omega

-- A branch above the bound has paid all future demands. Each step
-- checks the current word before descending to its two children.
def test (bound n r x a : ℕ) (more : Bool) :=
  Nat.ble bound r || (Nat.ble (short n) r &&
    (!(n == 47) || decide (bound ≤ r + extra x a))) && more

def scan (bound : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,n,x,_,_,a,_,_,r => test bound n r x a true
  | k+1,n,x,y,z,a,b,c,r =>
    test bound n r x a (
       scan bound k (n+1) ((x <<< 6) ||| 64) ((y <<< 3) ||| 8) ((z <<< 2) ||| 4)
          (a <<< 6) (b <<< 3) (c <<< 2) (r + modPay x y z) &&
       scan bound k (n+1) (x <<< 6) (y <<< 3) (z <<< 2)
          ((a <<< 6) ||| 64) ((b <<< 3) ||| 8) ((c <<< 2) ||| 4)
          (r + modPay a b c))

theorem scan_sound (bound f m : ℕ) (col : Colour) (u : Bool)
    (n x y z a b c r : ℕ) (hn : n ≤ m) (hm : m ≤ n + f)
    (hx : Rep col n u 6 x) (hy : Rep col n u 3 y) (hz : Rep col n u 2 z)
    (ha : Rep col n (!u) 6 a) (hb : Rep col n (!u) 3 b) (hc : Rep col n (!u) 2 c)
    (hr : r ≤ (hits n col).card) (h : scan bound f n x y z a b c r) :
    Good bound m col := by
  induction f generalizing n x y z a b c r
  all_goals
    rw [scan, test] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
    rcases h with done|⟨⟨hcost,hbonus⟩,more⟩
    · exact enough (done.trans (hr.trans (card_le_card (persist col hn))))
    by_cases hnm : m = n
    · subst m
      refine ⟨le_trans (min_le_right _ _) (hcost.trans hr),fun he => ?_⟩
      subst n
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, false_or] at hbonus
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      exact hbonus.trans (Nat.add_le_add hr (extra_le hx ha))
  · omega
  · rename_i f ih
    have hu : col n = u ∨ col n = (!u) := by cases col n <;> cases u <;> decide
    rcases hu with hleft|hright
    · exact ih (n+1) _ _ _ _ _ _ _ (by omega) (by omega)
        (hx.put hleft) (hy.put hleft) (hz.put hleft) ha.shift hb.shift hc.shift
        ((Nat.add_le_add_right hr _).trans (new_hits hleft hx hy hz)) more.1
    · exact ih (n+1) _ _ _ _ _ _ _ (by omega) (by omega)
        hx.shift hy.shift hz.shift (ha.put hright) (hb.put hright) (hc.put hright)
        ((Nat.add_le_add_right hr _).trans (new_hits hright ha hb hc)) more.2

-- The first colour is the distinguished colour, whichever it is.
def check (bound stop : ℕ) := scan bound (stop-1) 1 64 8 4 0 0 0 0

theorem check_sound {bound stop : ℕ} (h : check bound stop)
    (m : ℕ) (hm : m ≤ stop) (c : Colour) : Good bound m c := by
  by_cases hp : m = 0
  · subst m
    simp [Good,short]
  exact scan_sound bound (stop-1) m c (c 0) 1 64 8 4 0 0 0 0 (by omega) (by omega)
    (rep_first c 6) (rep_first c 3) (rep_first c 2)
    (rep_zero _ _ _ _) (rep_zero _ _ _ _) (rep_zero _ _ _ _) (Nat.zero_le _) h

theorem tests_of_check (h : check 13 50) : Tests434 := by
  constructor
  · intro m hm c
    have hs : short m ≤ 13 := by unfold short; omega
    simpa only [min_eq_right hs] using (check_sound h m hm c).1
  · intro c
    exact (check_sound h 47 (by decide) c).2 rfl

#print axioms tests_of_check

-- Split the kernel workload into closed subgoals. The early levels
-- have zero demand, so a fork does not require checking the node.
theorem fork {bound k n x y z a b c r : ℕ} (hn : n ≤ 34)
    (left : scan bound k (n+1) ((x <<< 6) ||| 64) ((y <<< 3) ||| 8) ((z <<< 2) ||| 4)
          (a <<< 6) (b <<< 3) (c <<< 2) (r + modPay x y z))
    (right : scan bound k (n+1) (x <<< 6) (y <<< 3) (z <<< 2)
          ((a <<< 6) ||| 64) ((b <<< 3) ||| 8) ((c <<< 2) ||| 4)
          (r + modPay a b c)) :
    scan bound (k+1) n x y z a b c r := by
  have hs : short n = 0 := by unfold short; omega
  have he : n ≠ 47 := by omega
  rw [scan, test]
  simp [he,hs,left,right,Nat.ble_eq]

-- Negative controls: an underpaid node must never pass the test.
example : scan 1 0 35 0 0 0 0 0 0 0 = false := by decide +kernel
example : scan 13 0 47 0 0 0 0 0 0 12 = false := by decide +kernel

#print axioms scan_sound
#print axioms fork

end Rough1186.Fast434
