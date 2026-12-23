import Binary

/- Nonvacuity on every finite set of logical vertices. The solver may guess the
   entire assignment. It probes exactly the guard-one entries and checks all bits.
   Honesty is required on every successful walk, not only on one guessed run. -/
namespace Phase6B.Honest
open Classical Phase6B.Thrifty Phase6B.Guard Phase6B.Binary
noncomputable section

variable {V : Type}

abbrev State (V : Type) := (V → Bool) × (V → Bool)

def tick (seen : V → Bool) (v y : V) := if y=v then true else seen y

def solver (P : V → List V) (z : V) : Machine (State V) V where
  start := fun s => s.1 z=true ∧ ∀ v, s.2 v=false
  goal := fun s => ∀ v, s.2 v=true
  edge := fun s x a b t =>
    ∃ v pat, Agrees s.1 pat (P v) ∧ x=Gate.data v pat ∧
     a=(fun _ => true) ∧ b=s.1 v ∧ t.1=s.1 ∧ t.2=tick s.2 v

variable {P : V → List V} {f : V → Bool} {z : V} {s u v t : State V}

theorem step (e : physicalStep P (solver P z) f s t) :
    t.1=s.1 ∧ ∃ y, f y=s.1 y ∧ t.2=tick s.2 y := by
  obtain ⟨_,_,_,y,pat,_,rfl,rfl,yes,eq,last⟩ := e
  exact ⟨eq,y,yes,last⟩

theorem fixed (p : Path P (solver P z) f s t) : s.1=t.1 := by
  induction p with
  | refl => rfl
  | cons e _ ih => exact (step e).1.symm.trans ih

theorem preserve (p : Path P (solver P z) f s t)
    (old : ∀ y, s.2 y=true → s.1 y=f y) :
    ∀ y, t.2 y=true → t.1 y=f y := by
  induction p with
  | refl => exact old
  | cons e _ ih =>
    obtain ⟨eq,y,yes,last⟩ := step e
    apply ih
    intro w checked
    rw [eq]
    by_cases h : w=y
    · subst w
      exact yes.symm
    exact old w (by simpa [last,tick,h] using checked)

theorem correct_guess (p : Path P (solver P z) f s t)
    (ini : (solver P z).start s) (fin : (solver P z).goal t) : t.1=f := by
  have inv := preserve p (fun y h => False.elim (by rw [ini.2 y] at h; contradiction))
  funext y
  exact inv y (fin y)

theorem sound (p : accepted P (solver P z) f) : f z=true := by
  obtain ⟨s,t,ini,path,fin⟩ := p
  rw [← correct_guess path ini fin,← fixed path]
  exact ini.1

theorem append (l : Path P (solver P z) f s u)
    (r : Path P (solver P z) f u t) : Path P (solver P z) f s t := by
  induction l with
  | refl => exact r
  | cons e _ ih => exact .cons e (ih r)

theorem all_honest (P : V → List V) (z : V) : honest P (solver P z) z := by
  intro f _ s u v t x a ini pre valid e post fin
  have ed : physicalStep P (solver P z) f u v := ⟨x,a,valid,e⟩
  have gt := correct_guess (append pre (.cons ed post)) ini fin
  have eq : u.1=f := (fixed (.cons ed post)).trans gt
  obtain ⟨y,pat,ag,rfl,rfl,_,_,_⟩ := e
  rw [eq] at ag
  intro p hp
  rw [List.mem_singleton.mp hp]
  simp [val,ag]

theorem finish (P : V → List V) (z : V) (f seen : V → Bool)
    (left : List V) (missing : ∀ y, seen y=false → y ∈ left) :
    ∃ t, Path P (solver P z) f (f,seen) t ∧ (solver P z).goal t := by
  induction left generalizing seen with
  | nil =>
    refine ⟨_,.refl,?_⟩
    intro y
    change seen y=true
    cases e : seen y with
    | true => rfl
    | false => exact False.elim (List.not_mem_nil (missing _ e))
  | cons y ys ih =>
    have rest : ∀ v, tick seen y v=false → v ∈ ys := by
      intro v h
      by_cases eq : v=y
      · simp [tick,eq] at h
      have no : seen v=false := by simpa [tick,eq] using h
      exact (List.mem_cons.mp (missing v no)).resolve_left eq
    obtain ⟨t,p,fin⟩ := ih _ rest
    obtain ⟨pat,m,ag⟩ := pattern_exists (P y) f
    refine ⟨t,.cons ?_ p, fin⟩
    exact ⟨.data y pat,fun _ => true,m,y,pat,ag,rfl,rfl,rfl,rfl,rfl⟩

theorem complete (P : V → List V) (z : V) (xs : List V) (all : ∀ x, x ∈ xs) :
    solves P (solver P z) z := by
  intro f
  rw [out]
  refine ⟨sound,?_⟩
  intro ft
  obtain ⟨t,p,fin⟩ := finish P z f (fun _ => false) xs (fun x _ => all x)
  exact ⟨_,t,⟨ft,fun _ => rfl⟩,p,fin⟩

theorem cube_all {xs : List V} {f : V → Bool}
    (covered : ∀ v, f v=false → v ∈ xs) : f ∈ cube xs := by
  induction xs generalizing f with
  | nil =>
    have e : f=(fun _ => true) := by
      funext v
      cases e : f v with
      | true => rfl
      | false => exact False.elim (List.not_mem_nil (covered v e))
    rw [e,cube]
    exact List.mem_cons_self
  | cons y ys ih =>
    rw [cube,List.mem_append]
    cases h : f y with
    | true =>
      refine .inl (ih ?_)
      intro v hv
      exact (List.mem_cons.mp (covered v hv)).resolve_left (fun e => by subst v; simp [h] at hv)
    | false =>
      refine .inr (List.mem_map.mpr ⟨flipAt f y,ih ?_,twice f y⟩)
      intro v hv
      by_cases e : v=y
      · simp [flipAt,e,h] at hv
      have no : f v=false := by simpa [flipAt,e] using hv
      exact (List.mem_cons.mp (covered v no)).resolve_left e

theorem nonempty (P : V → List V) (z : V) (xs : List V) (all : ∀ x, x ∈ xs) :
    ∃ (B : Machine (State V) V) (states : List (State V)),
      solves P B z ∧ honest P B z ∧ ∀ q, q ∈ states := by
  let D := cube xs
  have full : ∀ f : V → Bool, f ∈ D := fun _ => cube_all (fun v _ => all v)
  refine ⟨solver P z, D.flatMap (fun f => D.map (fun g => (f,g))),
    complete P z xs all,all_honest P z,?_⟩
  intro q
  exact List.mem_flatMap.mpr ⟨q.1,full _,List.mem_map.mpr ⟨q.2,full _,rfl⟩⟩

#print axioms all_honest
#print axioms complete
#print axioms nonempty

end
end Phase6B.Honest
