import FirstBatch.VI.ClockTraceMachine

/-!
# Replay up to the clock limit

The forward direction for arbitrary prefixes needs no cycle deletion.
For accepting paths the number of simple-path vertices, including the
last one, bounds the number of steps plus one.
-/

namespace FirstBatch.VI.ClockTrace
open Phase7B Phase7B.TapeMachine Phase6B.Shift Halt

variable {S : Type} {n w k l a : ℕ} {h : 0 < w}
  {M : System n S} {x : Tape n} {u t : List (Fin n)} {p q r : S}
  {c d : Clock w}

theorem prepend_pass (e : Pass c (some d) l)
    {z : S × Clock w} (path : Prefix (wrap h M) x (p,d) z t k) :
    ∃ j, Prefix (wrap h M) x (p,c) z t j := by
  generalize eq : some d = o at e
  induction e with
  | here =>
    cases Option.some.inj eq
    exact ⟨_,path⟩
  | stop => contradiction
  | @step c d _ _ e _ ih =>
    obtain ⟨_,g⟩ := ih eq
    exact ⟨_,.step (q:=(p,d)) (u:=[]) (step_iff.mpr (.inr ⟨e,rfl,rfl⟩)) g⟩

theorem lift (h : 0 < w) (e : Prefix M x p q t k) {a : ℕ} (fit : a+k < 2^w) :
    ∃ j, Prefix (wrap h M) x (p,home h a) (q,home h (a+k)) t j := by
  induction e generalizing a with
  | empty => exact ⟨_,.empty _⟩
  | @step p r q u t k g _ ih =>
    have fresh : a+1 < 2^w := by omega
    have sweep := round h (show a < 2^w by omega)
    rw [result,if_pos fresh] at sweep
    obtain ⟨_,z⟩ := ih (a:=a+1) (by omega)
    obtain ⟨_,path⟩ := prepend_pass sweep z
    rw [show a+(k+1) = a+1+k by omega]
    exact ⟨_,.step (step_iff.mpr (.inl ⟨rfl,g,rfl⟩)) path⟩

/-- Even the last transition that triggers overflow can be copied. -/
theorem lift_prefix (h : 0 < w) (e : Prefix M x p q t k) {a : ℕ} (fit : a+k ≤ 2^w) :
    ∃ d j, Prefix (wrap h M) x (p,home h a) (q,d) t j := by
  induction e generalizing a with
  | empty => exact ⟨_,_,.empty _⟩
  | @step p r q u t k g rest ih =>
    by_cases fresh : a+1 < 2^w
    · have sweep := round h (show a < 2^w by omega)
      rw [result,if_pos fresh] at sweep
      obtain ⟨_,_,z⟩ := ih (a:=a+1) (by omega)
      obtain ⟨_,path⟩ := prepend_pass sweep z
      exact ⟨_,_,.step (step_iff.mpr (.inl ⟨rfl,g,rfl⟩)) path⟩
    · have ek : k = 0 := by omega
      subst k
      cases rest
      exact ⟨_,_,.step (q:=(r,beginScan (home h a)))
        (step_iff.mpr (.inl ⟨rfl,g,rfl⟩)) (.empty _)⟩

def Projects (h : 0 < w) (M : System n S) (x : Tape n) (p : S) (c : Clock w)
    (k : ℕ) : Prop :=
  ∀ ⦃z u l⦄, Prefix (wrap h M) x (p,c) z u l → ∃ j ≤ k, Prefix M x p z.1 u j

theorem pass_projects {o : Option (Clock w)} (e : Pass c o l)
    (good : ∀ d, o = some d → Projects h M x p d k) :
    Projects h M x p c k := by
  induction e with
  | here => exact good _ rfl
  | stop blocked stop =>
    intro q t j f
    cases f with
    | empty => exact ⟨0,Nat.zero_le _,.empty _⟩
    | step g _ =>
      rcases step_iff.mp g with ⟨a,_,_⟩|⟨a,_,_⟩
      · contradiction
      · rw [stop] at a
        contradiction
  | @step c d t l e _ ih =>
    intro q u j f
    cases f with
    | empty => exact ⟨0,Nat.zero_le _,.empty _⟩
    | @step _ z _ _ _ _ g f =>
      rcases step_iff.mp g with ⟨a,_,_⟩|⟨a,b,rfl⟩
      · rw [ready_quiet a] at e
        contradiction
      · have he : z = (p,d) := Prod.ext b (Option.some.inj (a.symm.trans e))
        subst z
        exact ih good f

theorem project_cap (h : 0 < w) (M : System n S) (x : Tape n) (p : S)
    {a : ℕ} (ha : a < 2^w) : Projects h M x p (home h a) (2^w-a) := by
  intro r t k y
  cases y with
  | empty => exact ⟨0,Nat.zero_le _,.empty _⟩
  | @step _ z _ u t l g y =>
    rcases step_iff.mp g with ⟨_,move,b⟩|⟨e,_,_⟩
    · have e : z = (z.1,beginScan (home h a)) := Prod.ext rfl b
      rw [e] at y
      have bound : Projects h M x z.1 (beginScan (home h a)) (2^w-(a+1)) := by
        apply pass_projects (round h ha)
        intro d e
        rw [result] at e
        split at e
        next ha' =>
          cases Option.some.inj e
          exact project_cap h M x _ ha'
        next => contradiction
      obtain ⟨j,l,path⟩ := bound y
      exact ⟨j+1,by omega,.step move path⟩
    · rw [ready_quiet (show (home h a).mode = .ready from rfl)] at e
      contradiction
termination_by 2^w-a
decreasing_by omega

/-- Equality of prefix traces at a specified projected endpoint. The only
restriction on the source computation is the number of source steps. -/
theorem prefixes (h : 0 < w) (M : System n S) (x : Tape n) (p q : S) (t) :
    (∃ d j, Prefix (wrap h M) x (p,home h 0) (q,d) t j) ↔
      ∃ k ≤ 2^w, Prefix M x p q t k := by
  constructor
  · rintro ⟨d,j,y⟩
    exact project_cap h M x p (Nat.two_pow_pos _) y
  · rintro ⟨k,l,y⟩
    exact lift_prefix h y (by omega)

theorem simple_prefix {vs : List S} (e : Simple M.final (edge M x) p vs t) :
    ∃ q k, Prefix M x p q t k ∧ M.final q ∧ k+1 = vs.length := by
  induction e with
  | done f => exact ⟨_,_,.empty _,f,rfl⟩
  | step g _ _ ih =>
    obtain ⟨q,k,path,f,hk⟩ := ih
    exact ⟨_,_,.step g path,f,congrArg Nat.succ hk⟩

/-- Reducing a successful computation never charges a new address. -/
theorem reduce_run (h : 0 < w) (pool : List S) (full : ∀ s, s ∈ pool)
    (size : pool.length ≤ 2^w) (e : M.Run x p t) :
    ∃ u, (wrap h M).Run x (p,home h 0) u ∧ u.Sublist t ∧ cost u ≤ cost t := by
  obtain ⟨vs,u,g,_,hk,_,sub,b⟩ := erase_cycles e pool full
  obtain ⟨q,k,path,f,hk'⟩ := simple_prefix g
  obtain ⟨j,run⟩ := lift h path (a:=0) (by omega)
  exact ⟨u,run.run ⟨rfl,f⟩,sub,b⟩

theorem accepted (h : 0 < w) (M : System n S) (pool : List S) (full : ∀ s, s ∈ pool)
    (size : pool.length ≤ 2^w) (x : Tape n) :
    (wrap h M).Accepts x ↔ M.Accepts x := by
  constructor
  · rintro ⟨_,q⟩
    exact ⟨_,project_run q⟩
  · rintro ⟨_,q⟩
    obtain ⟨u,y,_⟩ := reduce_run h pool full size q
    exact ⟨u,y⟩

theorem bounded (h : 0 < w) (M : System n S) (pool : List S) (full : ∀ s, s ∈ pool)
    (size : pool.length ≤ 2^w) (k : ℕ) :
    (wrap h M).Bounded k ↔ M.Bounded k := by
  constructor
  · intro b x a
    obtain ⟨u,y,hb⟩ := b x ((accepted h M pool full size x).mpr a)
    exact ⟨u,project_run y,hb⟩
  · intro b x a
    obtain ⟨u,y,hb⟩ := b x ((accepted h M pool full size x).mp a)
    obtain ⟨v,r,_,l⟩ := reduce_run h pool full size y
    exact ⟨v,r,Nat.le_trans l hb⟩

end FirstBatch.VI.ClockTrace
