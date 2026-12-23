import Charges

/- Actual successful walks give a black interval trace, with a correct cut
   state at every time before the first production of the target. -/
namespace Phase6B.History
open Classical Phase6B.Semantic Phase6B.Visits Phase6B.LocalPrice
     Phase6B.Packing Phase6B.Charges Phase6B.LocalCount
noncomputable section
variable {A B Q : Type}

def Required (g : A → A → A) (x y : A) :=
  ∀ a b, g a b = y → x=a ∨ x=b

inductive Below (g : A → A → A) (s z : A) : A → Prop
  | root : Below g s z z
  | step {x y} : Below g s z y → y ≠ s → Required g x y → Below g s z x

def Black (g : A → A → A) (P : TraceOf A) :=
  ∀ i x y, Required g x y → y ∈ P (i+1) → y ∉ P i → x ∈ P i

variable {g : A → A → A} {s z : A} {P : TraceOf A}

theorem back (play : Black g P) {a b : Nat} {x y : A}
    (edge : Required g x y) (touched : Touch P a b y) (free : y ∉ P a) :
    Touch P a b x := by
  obtain ⟨t,l,r,m,first⟩ := Band.earliest (P:=fun t => y ∈ P t) touched
  have ne : a ≠ t := fun eq => free (eq.symm ▸ m)
  refine ⟨t-1,by omega,by omega,play (t-1) x y edge ?_ (first _ (by omega) (by omega))⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)]

theorem seen (play : Black g P) {n : Nat} (start : P 0 ⊆ [s]) (stop : P n = [z])
    {x : A} (anc : Below g s z x) : Touch P 0 n x := by
  induction anc with
  | root => exact ⟨n,Nat.zero_le _,Nat.le_refl _,by rw [stop]; simp⟩
  | step _ ne e ih => exact back play e ih (fun h => ne (List.mem_singleton.mp (start h)))

theorem terminal (P : TraceOf A) {i : Nat} {v : A} {W : List (Block A)}
    (inc : P i ⊆ [v]) (no : v ∉ pool W) : fee P W i=0 := by
  induction W with
  | nil => rfl
  | cons U W ih =>
    have n : v ∉ U.cells ++ pool W := no
    have z : occ P i U = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x m
      obtain ⟨cell,ent⟩ := sel_mem.mp m
      have eq := List.mem_singleton.mp (inc ent)
      exact n (List.mem_append.mpr (.inl (eq ▸ cell)))
    have rest := ih (fun m => n (List.mem_append.mpr (.inr m)))
    change excess P i U + fee P W i = 0
    rw [rest,excess,z]
    simp

def cons (l : List A) (P : TraceOf A) : TraceOf A
  | 0 => l
  | n+1 => P n

variable [DecidableEq A] {G : Program Q B} {f : A → B} {R : B}
    {t : B → B → B} {u v : Q}

def Record (G : Program Q B) (g : A → A → A) (s : A) (R : B)
    (f : A → B) (P : TraceOf A) (n : Nat) :=
  ∀ i < n, ∃ q, Cut G g s R q f (P i)

theorem prepend {x y : A} {pre : List A} {n : Nat} (pb : Black g P)
    (inX : x ∈ pre) (inY : y ∈ pre)
    (sub : P 0 ⊆ g x y :: pre) (cut : Cut G g s R u f pre)
    (old : Record G g s R f P n) :
    Black g (cons pre P) ∧ Record G g s R f (cons pre P) (n+1) := by
  constructor
  · intro i c d link post no
    cases i with
    | zero =>
      have eq := (List.mem_cons.mp (sub post)).resolve_right no
      rcases link x y eq.symm with rfl|rfl
      · exact inX
      · exact inY
    | succ i => exact pb i c d link post no
  · intro i hi
    cases i with
    | zero => exact ⟨u,cut⟩
    | succ i => exact old i (by omega)

theorem run_aux (d : Lift g f s t R) (fi : inj f) (sf : Sound G R (f z))
    (ne : R ≠ f z) {xs} (p : Trace G g f u xs v)
    (last : v=G.accept) (r : Reach G t u) (rb : Reach G (ban t R (f z)) u) :
    ∃ (P : TraceOf A) (n : Nat), P 0 = need g xs ∧ P n = [z] ∧ Black g P ∧ Record G g s R f P n := by
  induction p with
  | stop q =>
    have ra : Reach G (ban t R (f z)) G.accept := last ▸ rb
    exact False.elim (sf ra _ (ban_closed t ne) rfl)
  | @more a b c x y tail e rest ih =>
    let l := need g ((x,y)::tail)
    have cx : x ∈ l := need_step.mpr (.inl rfl)
    have cy : y ∈ l := need_step.mpr (.inr (.inl rfl))
    have cut : Cut G g s R a f l := by
      subst c
      exact ⟨t,(x,y)::tail,d,r,.more e rest,List.Subset.refl _⟩
    by_cases eq : g x y=z
    · let P : TraceOf A := fun _ => [z]
      have black : Black g P := fun _ _ _ _ h no => False.elim (no h)
      have rec0 : Record G g s R f P 0 := fun _ h => False.elim (Nat.not_lt_zero _ h)
      have incl : P 0 ⊆ g x y :: l :=
        fun _ m => List.mem_cons.mpr (.inl ((List.mem_singleton.mp m).trans eq.symm))
      exact ⟨cons l P,1,rfl,rfl,prepend black cx cy incl cut rec0⟩
    have other : f (g x y) ≠ f z := fun h => eq (fi h)
    obtain ⟨P,n,start,finish,pb,re⟩ := ih last (reach_next d r e) (ban_step d rb e other)
    have incl : P 0 ⊆ g x y :: l := by
      rw [start]
      intro j hj
      by_cases same : j=g x y
      · exact List.mem_cons.mpr (.inl same)
      exact List.mem_cons.mpr (.inr (need_step.mpr (.inr (.inr ⟨hj,same⟩))))
    exact ⟨cons l P,n+1,rfl,finish,prepend pb cx cy incl cut re⟩

#print axioms back
#print axioms terminal
#print axioms run_aux

def Frame (g : A → A → A) (s z : A) (base : List A) (C : Nat)
    (U : Block A) (W : List (Block A)) :=
  Network (Required g) U W ∧
  (∀ j < 256*U.w, Below g s z (U.output j)) ∧
  (∀ X ∈ W, X.cells.length ≤ X.w*C) ∧
  (pool W).Nodup ∧ pool W ⊆ base

theorem account {C : Nat} {U : Block A} {W : List (Block A)}
    {states : List Q} {base : List A} (pc : 0 < C) (net : Frame g s z base C U W)
    (sc : ∀ q, q ∈ states) (sb : s ∉ base) (zb : z ∉ base)
    (si : SI G R) (sf : Sound G R (f z)) (d : Lift g f s t R)
    (fi : inj f) (ne : R ≠ f z) (r : Reach G t G.accept) :
    Recorded G g s R states base U.w C W f := by
  obtain ⟨structure',ancestry,sz,nd,inc⟩ := net
  obtain ⟨xs,path⟩ := pull si d r
  obtain ⟨P,n,first,last,play,cuts⟩ := run_aux d fi sf ne path rfl .root .root
  have initial : P 0 ⊆ [s] := by
    rw [first]
    intro x m
    by_cases eq : x=s
    · exact List.mem_singleton.mpr eq
    have out : R ≠ f x := fun e => eq (fi (e.symm.trans d.1.symm))
    exact False.elim (ban_not_needed si d fi out path .root m)
  have lo := terminal P (W:=W) initial (fun m => sb (inc m))
  have hi := terminal P (W:=W) (i:=n) (v:=z) (by rw [last]; exact List.Subset.refl _)
    (fun m => zb (inc m))
  have pass : Pass (Required g) P := fun _ _ _ _ e m free _ => back play e m free
  obtain ⟨i,_,limit,cost⟩ := peak structure' pass (Nat.zero_le n) lo hi
    (fun j hj => seen play initial last (ancestry j hj))
  have pos := (facts structure').2.2.1
  have lt : i < n := by
    have no : i ≠ n := by intro e; subst i; omega
    omega
  obtain ⟨q,t',ys,lt',prefix',suffix',ic⟩ := cuts i lt
  obtain ⟨L,mask,J,pick,sub⟩ := Packing.extract pc sz nd inc cost
  exact ⟨L,mask,q,sc q,J,pick,t',ys,lt',prefix',suffix',List.Subset.trans sub ic⟩

#print axioms account

end
end Phase6B.History
