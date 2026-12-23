import CacheProgram

namespace Phase7B.Probe
open Uniform

variable {C : Nat → Nat} {P : Program} {t : Term} {n q i k : Nat} {x : Tape n} {r : List (Fin n)}

theorem inner_cache (h : ceiling P n ≤ C n) (g : P.guard=.read t) (hi : i≤n)
    (p : Goes (ordinary P) x k q r) :
    Goes (cacheRules P t C) x k (box n i (bits x i) q) (scrub i r) := by
  induction p with
  | done =>
    rw [box_yes]
    exact .done
  | @go j s v u hq l hv _ ih =>
    obtain ⟨a,b⟩ := cached_valid (C:=C) (x:=x) g hi l hq hv
    have room := Nat.lt_of_lt_of_le (box_fits (P:=P) hi hq l (bits x i)) h
    have choice : v<(n+2)^(P.guesses+1) := Nat.lt_of_lt_of_le hv
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    rw [scrub_cat,←a]
    exact .go room ((box_live ..).mpr l) choice (by rw [b]; exact ih)

theorem inner_uncache (g : P.guard=.read t) (hi : i≤n)
    (p : Goes (cacheRules P t C) x k (box n i (bits x i) q) r) :
    ∃ u, Goes (ordinary P) x k q u ∧ r=scrub i u := by
  induction k generalizing q r with
  | zero =>
    generalize e : box n i (bits x i) q=j at p
    cases p
    rw [(box_one ..).mp e]
    exact ⟨[],.done,rfl⟩
  | succ k ih =>
    cases p with
    | @go _ _ v u _ l _ z =>
      have a := (box_live ..).mp l
      have ok : q<P.cap n ∧ v<P.branching n :=
        Classical.byContradiction fun no => z.not_two (cached_invalid hi a no)
      obtain ⟨p,w⟩ := cached_valid (C:=C) (x:=x) g hi a ok.1 ok.2
      rw [w] at z
      obtain ⟨m,hb,eq⟩ := ih z
      exact ⟨_,Goes.go (v:=v) ok.1 a ok.2 hb,by rw [scrub_cat,eq,p]⟩

theorem cached_run (h : ceiling P n ≤ C n) (g : P.guard=.read t) (hi : i≤n)
    (p : Has (ordinary P) x 0 r) : Has (cacheRules P t C) x 0 (saved i r) := by
  obtain ⟨k,z⟩ := p
  have y := inner_cache h g hi z
  have hc : 0<C n := Nat.lt_of_lt_of_le (Nat.succ_pos _) h
  have hv : i < (n+2)^(P.guesses+1) :=
    Nat.lt_of_lt_of_le (show i<n+2 by omega)
      (by simpa using (Nat.pow_le_pow_right (by omega : 0<n+2)
        (show 1≤P.guesses+1 by omega)))
  have a : (cacheRules P t C).reads n 0 i=ask n i := by
    simp only [cacheRules,flat,cached_first,first,Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)]
  have b : (cacheRules P t C).jump x 0 i=box n i (bits x i) 0 := by
    simp only [cacheRules,flat,cached_first,first,Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi),Action.to]
  rw [saved,←a]
  refine ⟨k+1,.go hc init_live hv ?_⟩
  rwa [b]

theorem uncached_run (g : P.guard=.read t) (p : Has (cacheRules P t C) x 0 r) :
    ∃ i u, i≤n ∧ Has (ordinary P) x 0 u ∧ r=saved i u := by
  obtain ⟨k,j⟩ := p
  cases j with
  | @go k _ v u _ _ _ y =>
    let i := v%(n+1)
    have hi : i≤n := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    have b : (cacheRules P t C).jump x 0 v=box n i (bits x i) 0 := by
      simp only [cacheRules,flat,cached_first,first,Action.to,i]
    rw [b] at y
    obtain ⟨s,a,e⟩ := inner_uncache g hi y
    exact ⟨i,s,hi,⟨k,a⟩,by rw [e,saved]; simp only [cacheRules,flat,cached_first,first,i]⟩

theorem memoize (P : Program) :
    ∃ A : Program, Single A ∧ ∀ {n} (x : Tape n) (t), Success A x t ↔
      ∃ i r, i≤n ∧ Success P x r ∧ t=saved i r := by
  obtain ⟨B,⟨a,g⟩,_,b⟩ := single_probe P
  obtain ⟨u,hu⟩ := ceiling_poly B
  obtain ⟨A,one,_,_,v⟩ := write_program (cache_fixed B a) u (B.guesses+1)
  refine ⟨A,one,?_⟩
  intro n x t
  let C := fun m : Nat => (m+2)^(u+2)
  have h : ceiling B n ≤ C n := Nat.le_trans (hu n) (Nat.pow_le_pow_right (by omega) (by omega))
  rw [counted,v]
  constructor
  · intro w
    obtain ⟨i,r,le,go,e⟩ := uncached_run (C:=C) g w
    exact ⟨i,r,le,(b x r).mp ((counted ..).mpr go),e⟩
  · rintro ⟨i,r,le,go,rfl⟩
    exact cached_run h g le ((counted ..).mp ((b x r).mpr go))

#print axioms memoize
end Phase7B.Probe
