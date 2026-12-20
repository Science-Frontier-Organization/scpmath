import Std
/- B6. Barrier compression for arbitrary monotone predicates and nondecreasing
query counts. Index 0 is a null position. Times 1,...,m include the final
comparison. No assumptions concerning regularity or step sizes here. -/
namespace Barriers
set_option maxHeartbeats 1500000

noncomputable def last (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => by
    classical
    exact if p (n+1) then n+1 else last p n

theorem last_spec (p : Nat → Prop) (n : Nat) :
    last p n ≤ n ∧ (last p n > 0 → p (last p n)) ∧
    ∀ i, i ≤ n → p i → i ≤ last p n := by
  induction n with
  | zero => simp [last]
  | succ n ih =>
    classical
    rw [last]
    split
    · simp_all
    · rename_i h
      refine ⟨by omega,ih.2.1,?_⟩
      intro i hi hp
      apply ih.2.2 _ _ hp
      apply Classical.byContradiction
      intro nh
      have eq : i=n+1 := by omega
      subst i
      exact h hp

-- b i q means the threshold at time i is too high given q counters.
-- g i q means the threshold is already met at that counter.
variable (b g : Nat → Nat → Prop)
def safeAt (q i : Nat) := ∀ t, 0<t → t≤i → ¬ b t q
noncomputable def F (m q : Nat) := last (safeAt b q) m + 1
noncomputable def S (m q : Nat) := last (fun i => g i q) (F b m q - 1)

theorem below (m q i : Nat) (hi : i≤m) : i<F b m q ↔ safeAt b q i := by
  have z := last_spec (safeAt b q) m
  constructor
  · intro u j hj hj'
    unfold F at u
    exact z.2.1 (by omega) j hj (by omega)
  · intro h
    unfold F
    have d := z.2.2 i hi h
    omega

theorem firstBad (m q : Nat) (u : F b m q ≤ m) : b (F b m q) q := by
  apply Classical.byContradiction
  intro h
  have v : safeAt b q (F b m q) := by
    intro i hi hi'
    by_cases a : i=F b m q
    · subst i
      exact h
    · exact (below b m q i (by omega)).mp (by omega) i hi (Nat.le_refl _)
  have w := (below b m q _ u).mpr v
  omega

def badMono := ∀ i q r, q≤r → b i r → b i q
def goodMono := ∀ i q r, q≤r → g i q → g i r

theorem sortedCuts (bh : badMono b) (gh : goodMono g) (m q r : Nat) (h : q≤r) :
    F b m q ≤ F b m r ∧ S b g m q ≤ S b g m r := by
  have lt := last_spec (safeAt b q) m
  have af : F b m q ≤ F b m r := by
    have saf : safeAt b r (last (safeAt b q) m) := by
      intro i hi u bi
      exact lt.2.1 (by omega) i hi u (bh i q r h bi)
    have a := (below b m r _ lt.1).mpr saf
    unfold F
    exact a
  refine ⟨af,?_⟩
  unfold S
  have l := last_spec (fun i => g i q) (F b m q - 1)
  by_cases a : 0 < last (fun i => g i q) (F b m q - 1)
  · apply (last_spec (fun i => g i r) (F b m r - 1)).2.2
    · omega
    · exact gh _ q r h (l.2.1 a)
  · omega

def ok (c : Nat → Nat) (i : Nat) := ∀ t, 0<t → t≤i → ¬ b t (c t)
def guard (f c : Nat → Nat) (k i : Nat) :=
  ∀ q, q≤k → f q ≤ i → q < c (f q)

variable (c : Nat → Nat)
def inc := ∀ i j, i≤j → c i ≤ c j

theorem ok_iff (m k i : Nat) (hi : i≤m) (bh : badMono b)
    (ch : inc c) (ck : ∀ t, t≤m → c t≤k) :
    ok b c i ↔ guard (F b m) c k i := by
  constructor
  · intro good q _ fq
    apply Classical.byContradiction
    intro he
    have z : 0 < F b m q := by unfold F; omega
    exact good _ z fq (bh _ _ q (by omega) (firstBad b m q (by omega)))
  · intro h t ht u bad
    have f : F b m (c t) ≤ t := by
      apply Classical.byContradiction
      intro hh
      exact (below b m (c t) t (by omega)).mp (by omega) t ht (Nat.le_refl _) bad
    have e := h (c t) (ck t (by omega)) (by omega)
    have w := ch _ _ f
    omega

def yes (m : Nat) := ∃ i, 0<i ∧ i≤m ∧ ok b c i ∧ g i (c i)
def answer (f s c : Nat → Nat) (k : Nat) :=
  ∃ q, q≤k ∧ 0<s q ∧ q≤c (s q) ∧ guard f c k (s q)

theorem compress (m k : Nat) (bh : badMono b) (gh : goodMono g)
    (ch : inc c) (ck : ∀ t, t≤m → c t≤k) :
    yes b g c m ↔ answer (F b m) (S b g m) c k := by
  constructor
  · rintro ⟨i,hi,u,safe,win⟩
    let q := c i
    have live : safeAt b q i := by
      intro t ht v bt
      exact safe t ht v (bh _ _ _ (ch _ _ v) bt)
    have f := (below b m q i u).mpr live
    let j := S b g m q
    have l := last_spec (fun t => g t q) (F b m q - 1)
    have lo : i≤j := l.2.2 i (by omega) win
    have hi' : j ≤ F b m q - 1 := l.1
    have le : j≤m := Nat.le_trans hi' (by
      unfold F
      simpa using (last_spec (safeAt b q) m).1)
    have sup := (below b m q j le).mp (by omega)
    refine ⟨q,ck _ u,Nat.lt_of_lt_of_le hi lo,ch _ _ lo,?_⟩
    apply (ok_iff b c m k j le bh ch ck).mp
    intro t ht v bad
    by_cases h : t≤i
    · exact safe t ht h bad
    · exact sup t ht v (bh _ q _ (ch i t (by omega)) bad)
  · rintro ⟨q,_,h,u,e⟩
    have l := last_spec (fun t => g t q) (F b m q - 1)
    have m' : S b g m q ≤ m := Nat.le_trans l.1 (by
      unfold F
      simpa using (last_spec (safeAt b q) m).1)
    exact ⟨_,h,m',(ok_iff b c m k _ m' bh ch ck).mpr e,gh _ _ _ u (l.2.1 h)⟩

#print axioms sortedCuts
#print axioms compress
end Barriers
