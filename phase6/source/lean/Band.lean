import Std

/- Interval induction for the private binary trees. Time can jump freely.
   Counters count distinct touched ports. Fees need no continuity assumption. -/
namespace Phase6B.Band
noncomputable section

abbrev Cost := Nat → Nat

structure Count where
  seen : Nat → Nat → Nat
  part : ∀ a i b, a ≤ i → i < b → seen a b ≤ seen a i + seen (i+1) b
  mono : ∀ a i j b, a ≤ i → i ≤ j → j ≤ b → seen i j ≤ seen a b

def In (a b u v : Nat) := a ≤ u ∧ u ≤ v ∧ v ≤ b

variable {a b i j u v c d h : Nat}

theorem nest (outer : In a b u v) (inner : In u v i j) : In a b i j :=
  ⟨Nat.le_trans outer.1 inner.1,inner.2.1,Nat.le_trans inner.2.2 outer.2.2⟩

def High (p : Cost) (h a b : Nat) := ∀ t, a ≤ t → t ≤ b → h ≤ p t

theorem restrict {p : Cost} (pay : High p h a b) (sub : In a b i j) :
    High p h i j := fun t l r => pay t (Nat.le_trans sub.1 l) (Nat.le_trans r sub.2.2)

def Goal (p : Cost) (s : Count) (h a b : Nat) :=
  ∃ i j, In a b i j ∧ High p h i j ∧ 180*h ≤ s.seen i j

theorem lift {p : Cost} {s : Count} (sub : In a b u v) (w : Goal p s h u v) :
    Goal p s h a b := by
  obtain ⟨i,j,r,f,n⟩ := w
  exact ⟨i,j,nest sub r,f,n⟩

def Rule (p : Cost) (s t : Count) (h : Nat) :=
  ∀ a b, a ≤ b → p a ≤ 3*h → p b ≤ 3*h → 80*h ≤ t.seen a b → Goal p s h a b

theorem earliest {P : Nat → Prop} (w : ∃ t, a ≤ t ∧ t ≤ b ∧ P t) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ P i ∧ ∀ t, a ≤ t → t < i → ¬ P t := by
  induction b with
  | zero =>
    obtain ⟨t,l,r,hp⟩ := w
    exact ⟨t,l,r,hp,by intro k _ hk; omega⟩
  | succ b ih =>
    by_cases old : ∃ t, a ≤ t ∧ t ≤ b ∧ P t
    · obtain ⟨i,l,r,hp,e⟩ := ih old
      exact ⟨i,l,by omega,hp,e⟩
    obtain ⟨t,l,r,hp⟩ := w
    exact ⟨t,l,r,hp,fun k kl kr h => old ⟨k,kl,by omega,h⟩⟩

theorem latest {P : Nat → Prop} (w : ∃ t, a ≤ t ∧ t ≤ b ∧ P t) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ P i ∧ ∀ t, i < t → t ≤ b → ¬ P t := by
  induction b with
  | zero =>
    obtain ⟨t,l,r,hp⟩ := w
    exact ⟨t,l,r,hp,by intro k h e; omega⟩
  | succ b ih =>
    obtain ⟨t,l,r,hp⟩ := w
    by_cases last : P (b+1)
    · exact ⟨b+1,by omega,Nat.le_refl _,last,by intro k h e; omega⟩
    have ne : t ≠ b+1 := fun e => last (e ▸ hp)
    obtain ⟨i,ll,rr,hp',e⟩ := ih ⟨t,l,by omega,hp⟩
    refine ⟨i,ll,by omega,hp',?_⟩
    intro k ki kr hk
    by_cases eq : k=b+1
    · exact last (eq ▸ hk)
    exact e k ki (by omega) hk

def Send (p : Cost) (s t : Count) (h : Nat) :=
  ∀ a b, a ≤ b → p a ≤ 6*h → p b ≤ 6*h → 40*h ≤ t.seen a b → 504*h ≤ s.seen a b

theorem enlarge (p : Cost) (k : Nat) (sub : In a b i j) (pay : High p k i j) :
    ∃ u v, In a b u v ∧ In u v i j ∧ (u = a ∨ p u < k) ∧ (v = b ∨ p v < k) ∧
      (∀ t, u < t → t < v → k ≤ p t) := by
  obtain ⟨ai,ij,jb⟩ := sub
  have L : ∃ u, a ≤ u ∧ u ≤ i ∧ (u=a ∨ p u < k) ∧ ∀ t, u < t → t ≤ i → k ≤ p t := by
    by_cases e : ∃ x, a ≤ x ∧ x ≤ i ∧ p x < k
    · obtain ⟨u,m,n,r,lt⟩ := latest e
      exact ⟨u,m,n,.inr r,fun t h f => Nat.le_of_not_gt (lt t h f)⟩
    · exact ⟨a,Nat.le_refl _,ai,.inl rfl,fun t h f =>
        Nat.le_of_not_gt (fun r => e ⟨t,Nat.le_of_lt h,f,r⟩)⟩
  have R : ∃ v, j ≤ v ∧ v ≤ b ∧ (v=b ∨ p v < k) ∧ ∀ t, j ≤ t → t < v → k ≤ p t := by
    by_cases e : ∃ x, j ≤ x ∧ x ≤ b ∧ p x < k
    · obtain ⟨v,m,n,r,lt⟩ := earliest e
      exact ⟨v,m,n,.inr r,fun t h f => Nat.le_of_not_gt (lt t h f)⟩
    · exact ⟨b,jb,Nat.le_refl _,.inl rfl,fun t h f =>
        Nat.le_of_not_gt (fun r => e ⟨t,h,Nat.le_of_lt f,r⟩)⟩
  obtain ⟨u,au,ui,ll,before⟩ := L
  obtain ⟨v,jv,vb,rr,after⟩ := R
  refine ⟨u,v,⟨au,by omega,vb⟩,⟨ui,ij,jv⟩,ll,rr,?_⟩
  intro x ux xv
  by_cases e : x ≤ i
  · exact before _ ux e
  by_cases f : j ≤ x
  · exact after _ f xv
  exact pay _ (by omega) (by omega)

theorem crop {p : Cost} {s : Count} (hp : 0 < h)
    (sub : In a b i j) (pay : ∀ t, i < t → t < j → h ≤ p t)
    (l : s.seen i i ≤ 7*h) (r : s.seen j j ≤ 7*h) (many : 200*h ≤ s.seen i j) :
    Goal p s h a b := by
  obtain ⟨ai,ij,jb⟩ := sub
  have ne : i ≠ j := by intro e; subst j; omega
  have first := s.part i i j (Nat.le_refl _) (by omega)
  have ne' : i+1 ≠ j := by intro e; subst j; omega
  have last := s.part (i+1) (j-1) j (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at last
  exact ⟨i+1,j-1,⟨by omega,by omega,by omega⟩,fun t ti tj => pay t ti (by omega),by omega⟩

theorem high_case {p : Cost} {s t : Count} (hp : 0 < h)
    (one : ∀ x, p x ≤ 6*h → s.seen x x ≤ 7*h) (link : Send p s t h)
    (lo : p a ≤ 6*h) (hi : p b ≤ 6*h) (sub : In a b i j)
    (pay : High p (3*h) i j) (many : 40*h ≤ t.seen i j) :
    Goal p s (2*h) a b := by
  obtain ⟨u,v,uv,mid,l,r,f⟩ := enlarge p (3*h) sub pay
  have lu : p u ≤ 6*h := by rcases l with rfl|h <;> omega
  have rv : p v ≤ 6*h := by rcases r with rfl|h <;> omega
  have send := link u v uv.2.1 lu rv
    (Nat.le_trans many (t.mono u i j v mid.1 mid.2.1 mid.2.2))
  have x := one u lu
  have y := one v rv
  exact crop (by omega) uv (fun t a b => Nat.le_trans (by omega) (f t a b))
    (by omega) (by omega) (by omega)

theorem middle {p : Cost} {t : Count}
    (exclude : ∀ i j, In a b i j → High p (3*h) i j → 40*h ≤ t.seen i j → False)
    (sub : In a b u v) (lots : 160*h ≤ t.seen u v) :
    ∃ i j, In u v i j ∧ p i < 3*h ∧ p j < 3*h ∧ 80*h ≤ t.seen i j := by
  have low : ∃ i, u ≤ i ∧ i ≤ v ∧ p i < 3*h := by
    apply Classical.byContradiction
    intro none
    apply exclude u v sub _ (by omega)
    exact fun x l r => Nat.le_of_not_gt (fun e => none ⟨x,l,r,e⟩)
  obtain ⟨i,ui,iv,li,first⟩ := earliest low
  obtain ⟨j,uj,jv,lj,last⟩ := latest low
  have ij : i ≤ j := Nat.le_of_not_gt (fun h => first j uj h lj)
  have l : t.seen u v ≤ 40*h + t.seen i v := by
    by_cases eq : u=i
    · subst i; omega
    have m := t.part u (i-1) v (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at m
    have small : ¬40*h ≤ t.seen u (i-1) :=
      exclude _ _ (nest sub ⟨Nat.le_refl _,by omega,by omega⟩)
        (fun x le gt => Nat.le_of_not_gt (first x le (by omega)))
    omega
  have r : t.seen i v ≤ t.seen i j + 40*h := by
    by_cases eq : j=v
    · subst j; omega
    have m := t.part i j v ij (by omega)
    have small : ¬40*h ≤ t.seen (j+1) v :=
      exclude _ _ (nest sub ⟨by omega,by omega,by omega⟩)
        (fun x le gt => Nat.le_of_not_gt (last x le gt))
    omega
  exact ⟨i,j,⟨ui,ij,jv⟩,li,lj,by omega⟩

#print axioms high_case
#print axioms middle

def Feed (p : Cost) (s t : Count) (h : Nat) :=
  ∀ a b, a ≤ b → p a ≤ 6*h → p b ≤ 6*h → 40*h ≤ t.seen a b → 248*h ≤ s.seen a b

theorem double {p A B : Cost} {s t aIn aOut bIn bOut : Count} (hp : 0 < h)
    (add : ∀ i, A i + B i ≤ p i)
    (one : ∀ i, p i ≤ 6*h → s.seen i i ≤ 7*h)
    (ss : Send p s t h) (sa : Send p s aIn h) (sb : Send p s bIn h)
    (ab : Feed p aOut bIn h) (bt : Feed p bOut t h)
    (left : Rule A aIn aOut h) (right : Rule B bIn bOut h) :
    Rule p s t (2*h) := by
  intro a b ord lo hi many
  apply Classical.byContradiction
  intro lose
  have no {w : Count} (link : Send p s w h) :
      ∀ x y, In a b x y → High p (3*h) x y → 40*h ≤ w.seen x y → False :=
    fun _ _ sub pay m => lose (high_case hp one link (by omega) (by omega) sub pay m)
  obtain ⟨i,j,ij,pi,pj,w⟩ := middle (no ss) (u:=a) (v:=b)
    ⟨Nat.le_refl _,ord,Nat.le_refl _⟩ (by omega)
  have fi := add i
  have fj := add j
  have reachB := bt i j ij.2.1 (by omega) (by omega) (by omega)
  obtain ⟨u,v,uv,highB,touchB⟩ := right i j ij.2.1 (by omega) (by omega) (by omega)
  obtain ⟨x,y,xy,px,py,w'⟩ := middle (no sb) (nest ij uv) (by omega)
  have fx := add x
  have fy := add y
  have reachA := ab x y xy.2.1 (by omega) (by omega) (by omega)
  obtain ⟨m,n,mn,highA,touchA⟩ := left x y xy.2.1 (by omega) (by omega) (by omega)
  have span := nest (nest (nest ij uv) xy) mn
  obtain ⟨k,l,kl,pk,pl,w''⟩ := middle (no sa) span (by omega)
  have reachS := sa k l kl.2.1 (by omega) (by omega) (by omega)
  refine lose ⟨k,l,nest span kl,?_,by omega⟩
  intro z kz zl
  have first := restrict highA kl z kz zl
  have last := restrict highB (nest xy (nest mn kl)) z kz zl
  have f := add z
  omega

def PrivateLeaf (p : Cost) (s t : Count) :=
  ∀ a b, a ≤ b → p a ≤ 3 → p b ≤ 3 → 80 ≤ t.seen a b →
    ∃ i, a ≤ i ∧ i ≤ b ∧ 1 ≤ p i ∧
      ∀ u v, In a b u v → u ≤ i → i ≤ v →
        (u=a ∨ p u < 1) → (v=b ∨ p v < 1) → 256 ≤ s.seen u v

theorem leaf {p : Cost} {s t : Count}
    (one : ∀ x, p x ≤ 3 → s.seen x x ≤ 7) (sep : PrivateLeaf p s t) :
    Rule p s t 1 := by
  intro a b ab l r many
  obtain ⟨i,ai,ib,pi,all⟩ := sep a b ab l r many
  obtain ⟨u,v,uv,mid,x,y,pay⟩ := enlarge p 1 (i:=i) (j:=i)
    ⟨ai,Nat.le_refl _,ib⟩ (by
      intro k ki ik
      have e : k=i := by omega
      exact e.symm ▸ pi)
  have res := all u v uv mid.1 mid.2.2 x y
  have lu : p u ≤ 3 := by rcases x with rfl|h <;> omega
  have rv : p v ≤ 3 := by rcases y with rfl|h <;> omega
  exact crop (by decide) uv pay (one u lu) (one v rv) (by omega)

#print axioms double
#print axioms leaf

end
end Phase6B.Band
