import Erdos1186.Profiles

/-!
Verified search for the local inequalities. The three masks per colour
dilate the distances from the next free position by 6, 3 and 2. A bit at
6d in their intersection witnesses a new progression of step d. All
arithmetic is on unbounded naturals.
-/

open Finset
namespace Rough1186.Search434

def pc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => if x = 0 then 0 else pc k (x &&& (x-1)) + 1

theorem pc_le (k x : ℕ) (s : Finset Edge)
    (h : ∀ i, x.testBit i → ∃ e ∈ s, 6*e.2 = i) : pc k x ≤ s.card := by
  induction k generalizing x s with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [pc]
    split
    · exact Nat.zero_le _
    next hn =>
      have lt : x &&& (x-1) < x := lt_of_le_of_lt Nat.and_le_right (by omega)
      obtain ⟨i,hi⟩ := Nat.exists_testBit_ne_of_ne lt.ne
      have xi : x.testBit i = true := by
        rw [Nat.testBit_and] at hi
        cases hh : x.testBit i <;> simp_all only [Bool.false_and]
      obtain ⟨e,he,ei⟩ := h i xi
      apply lt_of_le_of_lt (ih _ (s.erase e) ?_) (card_erase_lt_of_mem he)
      intro j hj
      obtain ⟨e',he',ej⟩ := h j (Bool.and_eq_true_iff.mp ((Nat.testBit_and ..) ▸ hj)).1
      refine ⟨e',mem_erase.mpr ⟨?_,he'⟩,ej⟩
      rintro rfl
      rw [← ej,ei] at hj
      exact hi (hj.trans xi.symm)

def Rep (c : Colour) (n : ℕ) (b : Bool) (k x : ℕ) : Prop :=
  ∀ i, x.testBit i → ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ k*d = i ∧ c (n-d) = b

theorem rep_zero (c : Colour) (n : ℕ) (b : Bool) (k : ℕ) : Rep c n b k 0 := by
  simp [Rep]

theorem rep_first (c : Colour) (k : ℕ) : Rep c 1 (c 0) k (2^k) := by
  intro i hi
  simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hi
  exact ⟨1,by decide,by decide,by omega,rfl⟩

theorem Rep.shift {c : Colour} {n k x : ℕ} {b : Bool} (hr : Rep c n b k x) :
    Rep c (n+1) b k (x <<< k) := by
  intro i hi
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨d,hp,hn,e,h⟩ := hr _ hi.2
  exact ⟨d+1,by omega,by omega,by rw [Nat.mul_succ]; omega,by simpa using h⟩

theorem Rep.put {c : Colour} {n k x : ℕ} {b : Bool} (hr : Rep c n b k x)
    (h : c n = b) : Rep c (n+1) b k ((x <<< k) ||| 2^k) := by
  intro i hi
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hi
  rcases hi with hi|hi
  · exact hr.shift _ hi
  · exact ⟨1,by decide,by omega,by omega,by simpa using h⟩

theorem mono4 {c : Colour} {a d : ℕ} {b : Bool}
    (h₀ : c a = b) (h₁ : c (a+d) = b) (h₂ : c (a+2*d) = b)
    (h₃ : c (a+3*d) = b) : Mono c (a,d) := by
  intro i hi
  change c (a+i*d) = c a
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> simp [h₀,h₁,h₂,h₃]

theorem persist (c : Colour) {n m : ℕ} (h : n ≤ m) : hits n c ⊆ hits m c := by
  intro e he
  obtain ⟨⟨hp,he⟩,hm⟩ := mem_hits.mp he
  exact mem_hits.mpr ⟨⟨hp, he.trans_le h⟩, hm⟩

theorem new_hits {c : Colour} {n x y z : ℕ} {b : Bool} (hb : c n = b)
    (hx : Rep c n b 6 x) (hy : Rep c n b 3 y) (hz : Rep c n b 2 z) :
    (hits n c).card + pc 16 (x &&& y &&& z) ≤ (hits (n+1) c).card := by
  rw [← card_sdiff_add_card_eq_card (persist c (Nat.le_succ n)), add_comm]
  apply Nat.add_le_add_right
  apply pc_le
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

def event (x a d : ℕ) : Bool :=
  x.testBit (6*(47-a)) && x.testBit (6*(47-(a+d))) &&
  x.testBit (6*(47-(a+2*d))) && x.testBit (6*(47-(a+3*d)))

theorem event_hit {c : Colour} {b : Bool} {x a d : ℕ} (hr : Rep c 47 b 6 x)
    (hp : 0 < d) (he : a + 3*d < 47) (h : event x a d) : (a,d) ∈ hits 47 c := by
  have same (i : ℕ) (hi : i < 47) (ht : x.testBit (6*(47-i))) : c i = b := by
    obtain ⟨j,_,_,e,eq⟩ := hr _ ht
    rwa [show 47-j=i by omega] at eq
  simp only [event, Bool.and_eq_true] at h
  exact mem_hits.mpr ⟨⟨hp,he⟩,mono4 (same _ (by omega) h.1.1.1)
    (same _ (by omega) h.1.1.2) (same _ (by omega) h.1.2) (same _ he h.2)⟩

def toll (x y a d w : ℕ) := if event x a d || event y a d then w else 0

def extra (x y : ℕ) :=
  toll x y 15 5 2 + toll x y 16 5 2 + toll x y 9 7 1 + toll x y 9 11 1

theorem extra_le {c : Colour} {x y : ℕ} {u v : Bool}
    (hx : Rep c 47 u 6 x) (hy : Rep c 47 v 6 y) :
    extra x y ≤ ∑ e ∈ hits 47 c, bonus e := by
  classical
  have cost (a d w : ℕ) (hp : 0 < d) (he : a + 3*d < 47) :
      toll x y a d w ≤ ∑ e ∈ hits 47 c, if e = (a,d) then w else 0 := by
    rw [sum_ite_eq']
    unfold toll
    split
    next ht =>
      have hm : (a,d) ∈ hits 47 c := (Bool.or_eq_true_iff.mp ht).elim
        (event_hit hx hp he) (event_hit hy hp he)
      rw [ite_eq_left hm]
    · exact Nat.zero_le _
  have split_bonus (e : Edge) : bonus e =
      (if e = (15,5) then 2 else 0) + (if e = (16,5) then 2 else 0) +
      (if e = (9,7) then 1 else 0) + (if e = (9,11) then 1 else 0) := by
    unfold bonus
    split_ifs <;> simp_all only [Prod.mk.injEq] <;> grind
  simp only [split_bonus,sum_add_distrib]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (cost 15 5 2 (by decide) (by decide)) (cost 16 5 2 (by decide) (by decide)))
      (cost 9 7 1 (by decide) (by decide))) (cost 9 11 1 (by decide) (by decide))

-- A branch above the bound has paid all future demands. Each step
-- checks the current word before descending to its two children.
def scan (bound : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | f,n,x,y,z,a,b,c,r =>
    decide (bound ≤ r) ||
    ((decide (min bound (short n) ≤ r) &&
      (!(n == 47) || decide (bound ≤ r + extra x a))) &&
     match f with
     | 0 => true
     | k+1 =>
       scan bound k (n+1) ((x <<< 6) ||| 64) ((y <<< 3) ||| 8) ((z <<< 2) ||| 4)
          (a <<< 6) (b <<< 3) (c <<< 2) (r + pc 16 (x &&& y &&& z)) &&
       scan bound k (n+1) (x <<< 6) (y <<< 3) (z <<< 2)
          ((a <<< 6) ||| 64) ((b <<< 3) ||| 8) ((c <<< 2) ||| 4)
          (r + pc 16 (a &&& b &&& c)))

def Good (bound m : ℕ) (c : Colour) :=
  min bound (short m) ≤ (hits m c).card ∧
  (m = 47 → bound ≤ ∑ e ∈ hits m c, (1 + bonus e))

theorem enough {bound m : ℕ} {c : Colour} (h : bound ≤ (hits m c).card) :
    Good bound m c := by
  refine ⟨le_trans (min_le_left _ _) h,fun _ => ?_⟩
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  exact le_trans h (Nat.le_add_right _ _)

theorem scan_sound (bound f m : ℕ) (col : Colour) (u : Bool)
    (n x y z a b c r : ℕ) (hn : n ≤ m) (hm : m ≤ n + f)
    (hx : Rep col n u 6 x) (hy : Rep col n u 3 y) (hz : Rep col n u 2 z)
    (ha : Rep col n (!u) 6 a) (hb : Rep col n (!u) 3 b) (hc : Rep col n (!u) 2 c)
    (hr : r ≤ (hits n col).card) (h : scan bound f n x y z a b c r) :
    Good bound m col := by
  induction f generalizing n x y z a b c r
  all_goals
    rw [scan] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with done|⟨⟨hcost,hbonus⟩,more⟩
    · exact enough (done.trans (hr.trans (card_le_card (persist col hn))))
    by_cases hnm : m = n
    · subst m
      refine ⟨hcost.trans hr,fun he => ?_⟩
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
          (a <<< 6) (b <<< 3) (c <<< 2) (r + pc 16 (x &&& y &&& z)))
    (right : scan bound k (n+1) (x <<< 6) (y <<< 3) (z <<< 2)
          ((a <<< 6) ||| 64) ((b <<< 3) ||| 8) ((c <<< 2) ||| 4)
          (r + pc 16 (a &&& b &&& c))) :
    scan bound (k+1) n x y z a b c r := by
  have hs : short n = 0 := by unfold short; omega
  have he : n ≠ 47 := by omega
  rw [scan]
  simp [he,hs,left,right]

-- Negative controls: an underpaid node must never pass the test.
example : scan 1 0 35 0 0 0 0 0 0 0 = false := by decide +kernel
example : scan 13 0 47 0 0 0 0 0 0 12 = false := by decide +kernel

#print axioms scan_sound
#print axioms fork

end Rough1186.Search434
