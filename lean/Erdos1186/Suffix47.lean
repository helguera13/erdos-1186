import Erdos1186.Search434

/-!
For any colouring whose 47-prefix lies in the proposed cover, independently
replay that prefix and the complete subtree through length 50. Only the
words themselves are inputs. The cost labels do not enter the checker.
-/

namespace Rough1186.Search434

-- Column three of the records beginning "47 " in audit_596b439/tree.txt.
def cover47 : List ℕ := [89963375811632, 39189263267912, 56781449312328, 39189263267944, 56781449312360,
  115350432083480, 116420584266296, 120818630777400, 83062271387076, 100654457431492,
  19918857577924, 90287601755588, 55103229666756, 24316904089028, 94685648266692,
  59501276177860, 83053685646788, 100645871691204, 83062275581380, 100654461625796,
  19918857610692, 83053681454532, 100645867498948, 83062271389124, 100654457433540,
  83053685648836, 100645871693252, 83062275583428, 19594631633956, 89963375811620,
  125147747900452, 28390724656164, 98759468833828, 89997735549988, 19596779117604,
  89965523295268, 89963380005924, 89963375812132, 89963375811748, 92103680177252,
  100899773199460, 19594631633972, 89963375811636, 125147747900468, 28390724656180,
  98759468833844, 89997735550004, 89963375811764, 80183233324148, 115367605412980,
  80166061843572, 115350433932404, 80183241712756, 115367613801588, 80166053459060,
  115350425547892, 80183233328244, 115367605417076, 92103680177268, 127288052266100,
  100899773199476, 80166061847668, 115350433936500, 80183241716852, 19918857577932,
  24316904089036, 9959428788962, 45143800877794, 12158452044514, 47342824133346,
  80166059994642, 44981687905810, 115350432083474, 49379734416914, 119748478594578,
  50774108837650, 121142853015314, 50739765876498, 121108510054162, 50774125614866,
  121142869792530, 50739749107474, 121108493285138, 50774108845842, 121142853023506,
  50739765884690, 121108510062354, 50774125623058, 46051840088626, 116420584266290,
  50449886599730, 120818630777394, 39837715155850, 48633808178058, 39189263267914,
  41978019521482, 50774112543690, 121142856721354, 50773055579082, 50774129320906,
  39189263267946, 80166059994650, 44981687905818, 115350432083482, 49379734416922,
  119748478594586, 39837715155866, 48633808178074, 41978019521498, 50774112543706,
  121142856721370, 50773055579098, 50771981837274, 50774129320922, 40091616662074,
  57683802706490, 116420584264250, 120818630775354, 40083030921786, 57675216966202,
  40091620856378, 57683806900794, 120818630744634, 50449890761274, 46051844217402,
  50449890728506, 120818614000186, 40083026729530, 57675212773946, 40091616664122,
  57683802708538, 120681191823930, 115870828452410, 120268874963514, 81236212177466,
  46051840088634, 116420584266298, 63644026133050, 134012770310714, 85634258688570,
  50449886599738, 120818630777402, 40083030923834, 57675216968250, 40091620858426,
  46051844282938, 50449890794042, 19594631633958, 89963375811622, 9959428788966,
  12158452044518, 121108493276950, 50774108837654, 121142853015318, 50739765876502,
  121108510054166, 50774125614870, 121142869792534, 50739749107478, 121108493285142,
  50774108845846, 121142853023510, 50739765884694, 121108510062358, 19594631633974,
  89963375811638, 115350425543798, 80183233324150, 115367605412982, 80166061843574,
  115350433932406, 80183241712758, 115367613801590, 80166053459062, 115350425547894,
  80183233328246, 115367605417078, 92103680177270, 100899773199478, 80166061847670,
  115350433936502, 64289518155406, 65389029783182, 50774112543694, 62358961819438,
  62358961819502]

def Covered47 : Prop :=
  ∀ c : Colour, (hits 47 c).card ≤ 12 →
    ∃ w ∈ cover47, ∀ i < 47, c i = if w.testBit i then !(c 0) else c 0

def follow (w : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,n,x,y,z,a,b,c,r => scan 13 3 n x y z a b c r
  | k+1,n,x,y,z,a,b,c,r =>
    if w.testBit n then
      follow w k (n+1) (x <<< 6) (y <<< 3) (z <<< 2)
          ((a <<< 6) ||| 64) ((b <<< 3) ||| 8) ((c <<< 2) ||| 4)
          (r + pc 16 (a &&& b &&& c))
    else
      follow w k (n+1) ((x <<< 6) ||| 64) ((y <<< 3) ||| 8) ((z <<< 2) ||| 4)
          (a <<< 6) (b <<< 3) (c <<< 2) (r + pc 16 (x &&& y &&& z))

theorem follow_sound (w k m : ℕ) (col : Colour) (u : Bool)
    (n x y z a b c r : ℕ) (hn : n+k ≤ m) (hm : m ≤ n+k+3)
    (hw : ∀ i < n+k, col i = if w.testBit i then !u else u)
    (hx : Rep col n u 6 x) (hy : Rep col n u 3 y) (hz : Rep col n u 2 z)
    (ha : Rep col n (!u) 6 a) (hb : Rep col n (!u) 3 b) (hc : Rep col n (!u) 2 c)
    (hr : r ≤ (hits n col).card) (h : follow w k n x y z a b c r) :
    Good 13 m col := by
  induction k generalizing n x y z a b c r with
  | zero =>
    rw [follow] at h
    exact scan_sound 13 3 m col u n x y z a b c r hn hm hx hy hz ha hb hc hr h
  | succ k ih =>
    rw [follow] at h
    have hu := hw n (by omega)
    split at h
    next ht =>
      rw [ite_eq_left ht] at hu
      exact ih (n+1) _ _ _ _ _ _ _ (by omega) (by omega) (fun i hi => hw i (by omega))
        hx.shift hy.shift hz.shift (ha.put hu) (hb.put hu) (hc.put hu)
        ((Nat.add_le_add_right hr _).trans (new_hits hu ha hb hc)) h
    next ht =>
      rw [ite_eq_right ht] at hu
      exact ih (n+1) _ _ _ _ _ _ _ (by omega) (by omega) (fun i hi => hw i (by omega))
        (hx.put hu) (hy.put hu) (hz.put hu) ha.shift hb.shift hc.shift
        ((Nat.add_le_add_right hr _).trans (new_hits hu hx hy hz)) h

def replay (w : ℕ) : Bool := follow w 47 0 0 0 0 0 0 0 0

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem all_replay : cover47.all replay := by decide +kernel

theorem suffix47 (h : Covered47) (m : ℕ) (hl : 47 ≤ m) (hu : m ≤ 50) (c : Colour) :
    Good 13 m c := by
  by_cases hs : (hits 47 c).card ≤ 12
  · obtain ⟨w,hw,hc⟩ := h c hs
    exact follow_sound w 47 m c (c 0) 0 0 0 0 0 0 0 0 hl hu hc
      (rep_zero _ _ _ _) (rep_zero _ _ _ _) (rep_zero _ _ _ _)
      (rep_zero _ _ _ _) (rep_zero _ _ _ _) (rep_zero _ _ _ _)
      (Nat.zero_le _) (List.all_eq_true.mp all_replay w hw)
  · exact enough (le_trans (show 13 ≤ (hits 47 c).card by omega) (Finset.card_le_card (persist c hl)))

theorem tests_of_cover (h : Covered47)
    (early : ∀ m : ℕ, m ≤ 43 → ∀ c : Colour, short m ≤ (hits m c).card) : Tests434 := by
  constructor
  · intro m hm c
    by_cases hl : 47 ≤ m
    · have hshort : short m ≤ 13 := by unfold short; omega
      simpa only [min_eq_right hshort] using (suffix47 h m hl hm c).1
    have he := early (min m 43) (min_le_right _ _) c
    have eq : short (min m 43) = short m := by unfold short; omega
    rw [eq] at he
    exact he.trans (Finset.card_le_card (persist c (min_le_left _ _)))
  · intro c
    exact (suffix47 h 47 le_rfl (by decide) c).2 rfl

#print axioms all_replay
#print axioms suffix47
#print axioms tests_of_cover

end Rough1186.Search434
