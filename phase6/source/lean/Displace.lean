import Std

/- Discrete subsequences for the displacement proof (An1–An3).
   Time, costs and distances are natural numbers. No interpolation is assumed. -/
namespace Phase6B.Displace
open Classical
noncomputable section

structure Gauge where
  d : Nat → Nat → Nat
  diag : ∀ x, d x x = 0
  tri : ∀ x y z, x ≤ y → y ≤ z → d x z ≤ d x y + d y z

def Next (T : Nat → Prop) (i j : Nat) : Prop :=
  T i ∧ T j ∧ i < j ∧ ∀ k, i < k → k < j → ¬ T k

def Short (T : Nat → Prop) (a b : Nat) (g : Gauge) (k : Nat) : Prop :=
  ∀ i j, a ≤ i → j ≤ b → Next T i j → g.d i j ≤ k

theorem Short.sub {T a b g k i j} (h : Short T a b g k)
    (u : a ≤ i) (v : j ≤ b) : Short T i j g k :=
  fun _ _ l r e => h _ _ (Nat.le_trans u l) (Nat.le_trans r v) e

theorem first {P : Nat → Prop} {b : Nat} (h : P b) :
    ∃ i, i ≤ b ∧ P i ∧ ∀ j, j < i → ¬P j := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases ex : ∃ i, i < b ∧ P i
    · obtain ⟨i,lt,p⟩ := ex
      obtain ⟨j,jle,pj,e⟩ := ih i lt p
      exact ⟨j,by omega,pj,e⟩
    · exact ⟨b,Nat.le_refl _,h,fun j u v => ex ⟨j,u,v⟩⟩

theorem lastAt {P : Nat → Prop} {a b : Nat} (p : P a) (ab : a ≤ b) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ P i ∧ ∀ j, i < j → j ≤ b → ¬P j := by
  induction b with
  | zero =>
    exact ⟨a,by omega,ab,p,fun _ _ _ => by omega⟩
  | succ b ih =>
    by_cases pb : P (b+1)
    · exact ⟨b+1,ab,by omega,pb,fun _ _ _ => by omega⟩
    · have l : a ≤ b := by
        refine Classical.byContradiction fun e => ?_
        have : a = b+1 := by omega
        exact pb (this ▸ p)
      obtain ⟨i,u,v,pi,e⟩ := ih l
      refine ⟨i,u,by omega,pi,?_⟩
      intro j ij jb pj
      by_cases q : j ≤ b
      · exact e j ij q pj
      · have : j = b+1 := by omega
        exact pb (this ▸ pj)

theorem afterAt {T : Nat → Prop} {a b : Nat} (p : T a) (q : T b) (ab : a < b) :
    ∃ i, i ≤ b ∧ Next T a i := by
  obtain ⟨i,le,⟨h,pi⟩,s⟩ := first (P := fun j => a < j ∧ T j) (b:=b) ⟨ab,q⟩
  exact ⟨i,le,p,pi,h,fun j aj ji pj => s j ji ⟨aj,pj⟩⟩

theorem beforeAt {T : Nat → Prop} {a b : Nat} (p : T a) (q : T b) (ab : a < b) :
    ∃ i, a ≤ i ∧ Next T i b := by
  obtain ⟨i,le,v,pi,s⟩ := lastAt p (b:=b-1) (by omega : a ≤ b-1)
  exact ⟨i,le,pi,q,by omega,fun j ij _ => s j ij (by omega)⟩

theorem trim {T : Nat → Prop} {a b k : Nat} {g : Gauge}
    (p : T a) (q : T b) (ab : a ≤ b) (steps : Short T a b g k)
    (lg : 2*k < g.d a b) :
    ∃ i j, a < i ∧ i < j ∧ j < b ∧ T i ∧ T j ∧ g.d a b ≤ g.d i j + 2*k := by
  have h : a < b := by
    refine Classical.byContradiction fun e => ?_
    have : a = b := by omega
    subst b
    rw [g.diag] at lg
    omega
  obtain ⟨i,le,f⟩ := afterAt p q h
  obtain ⟨j,ge,z⟩ := beforeAt p q h
  have l := steps a i (by omega) le f
  have r := steps j b ge (by omega) z
  obtain ⟨_,pi,ai,inn⟩ := f
  obtain ⟨pj,_,jb,_⟩ := z
  have h1 : i < b := by
    refine Classical.byContradiction fun e => ?_
    have : i = b := by omega
    subst i
    omega
  have h2 : a < j := by
    refine Classical.byContradiction fun e => ?_
    have : j = a := by omega
    subst j
    omega
  have ij : i ≤ j := by
    refine Classical.byContradiction fun e => ?_
    exact inn j h2 (by omega) pj
  have t1 := g.tri a i b (by omega) le
  have t2 := g.tri i j b ij (by omega)
  have neq : i ≠ j := by
    intro e
    subst j
    rw [g.diag] at t2
    omega
  exact ⟨i,j,ai,by omega,jb,pi,pj,by omega⟩

theorem threshold {T : Nat → Prop} {a b k u : Nat} {g : Gauge}
    (p : T a) (q : T b) (ab : a ≤ b) (steps : Short T a b g k)
    (pos : 0 < u) (lg : u ≤ g.d a b) :
    ∃ j, a < j ∧ j ≤ b ∧ T j ∧ u ≤ g.d a j ∧ g.d a j < u+k := by
  obtain ⟨j,le,⟨aj,pj,grow⟩,no⟩ :=
    first (P:=fun z => a ≤ z ∧ T z ∧ u ≤ g.d a z) (b:=b) ⟨ab,q,lg⟩
  have lt : a < j := by
    refine Classical.byContradiction fun e => ?_
    have : a = j := by omega
    subst j
    rw [g.diag] at grow
    omega
  obtain ⟨i,ai,z⟩ := beforeAt p pj lt
  have bound := steps i j ai le z
  obtain ⟨pi,_,ij,_⟩ := z
  have t := g.tri a i j ai (by omega)
  have small : g.d a i < u := by
    refine Classical.byContradiction fun e => ?_
    exact no i ij ⟨ai,pi,by omega⟩
  exact ⟨j,lt,le,pj,grow,by omega⟩

#print axioms trim
#print axioms threshold

structure Node where
  I : Gauge
  O : Gauge
  K : Gauge
  p : Nat → Nat
  w : Nat
  t : Nat
  wt : 0 < w
  tw : t ≤ w
  sub : ∀ i j, O.d i j ≤ K.d i j

def Success (D : Node) : Prop := ∀ (T : Nat → Prop) (a b : Nat),
    a ≤ b → T a → T b → Short T a b D.I (2*D.w) →
    D.p a ≤ 3*D.w → D.p b ≤ 3*D.w → 40*D.w ≤ D.O.d a b →
    ∃ i j, a ≤ i ∧ i ≤ j ∧ j ≤ b ∧ T i ∧ T j ∧ 200*D.w ≤ D.I.d i j ∧
      ∀ k, i ≤ k → k ≤ j → T k → D.t ≤ D.p k

def Reserve (D : Node) : Prop := D.t = 0 ∧ ∀ i j, D.p i ≤ 3*D.w →
    D.p j ≤ 3*D.w → 40*D.w ≤ D.O.d i j → 200*D.w ≤ D.I.d i j

def Large (D : Node) : Prop := ∀ i j, D.p i ≤ 3*D.w → D.p j ≤ 3*D.w →
    D.w ≤ D.K.d i j → 994*D.w ≤ D.I.d i j

def Low (D : Node) (T : Nat → Prop) (i : Nat) : Prop := T i ∧ D.p i < D.t

structure Fork (D A B : Node) : Prop where
  half : D.w = 2*A.w
  eq : B.w = A.w
  score : D.t = A.t+B.t
  bill : ∀ i, A.p i+B.p i ≤ D.p i
  left : ∀ i j, A.I.d i j ≤ D.K.d i j
  right : ∀ i j, B.I.d i j ≤ D.K.d i j
  out : ∀ i j, D.p i < D.t → D.p j < D.t →
    40*A.w ≤ D.O.d i j → D.O.d i j < 42*A.w → 40*A.w ≤ B.O.d i j
  mid : ∀ i j, D.p i < D.t → D.p j < D.t →
    40*A.w ≤ B.I.d i j → B.I.d i j < 42*A.w → 40*A.w ≤ A.O.d i j

theorem reserveDone {D : Node} (h : Reserve D) : Success D := by
  intro T a b ab p q _ pa pb lg
  exact ⟨a,b,Nat.le_refl _,ab,Nat.le_refl _,p,q,h.2 a b pa pb lg,
         fun _ _ _ _ => h.1.symm ▸ Nat.zero_le _⟩

theorem reduce {D : Node} (big : Large D)
    (fail : ∀ T a b, a ≤ b → Low D T a → Low D T b →
       Short (Low D T) a b D.K (D.w-1) → 38*D.w ≤ D.O.d a b → False) :
    Success D := by
  intro T a b ab p q steps pa pb lg
  let V : Nat → Prop := fun i => T i ∧ (i = a ∨ i = b ∨ D.p i < D.t)
  have va : V a := ⟨p,Or.inl rfl⟩
  have vb : V b := ⟨q,Or.inr (Or.inl rfl)⟩
  have fee : ∀ i, V i → D.p i ≤ 3*D.w := by
    rintro i ⟨_,rfl|rfl|small⟩
    · exact pa
    · exact pb
    · have := D.tw
      omega
  have pos := D.wt
  by_cases ex : ∃ i j, a ≤ i ∧ j ≤ b ∧ Next V i j ∧ D.w ≤ D.K.d i j
  · obtain ⟨i,j,ai,jb,⟨vi,vj,ij,no⟩,l⟩ := ex
    have far := big i j (fee i vi) (fee j vj) l
    obtain ⟨r,s,ir,rs,sj,pr,ps,dist⟩ :=
      trim vi.1 vj.1 (Nat.le_of_lt ij) (steps.sub ai jb) (by omega)
    refine ⟨r,s,by omega,by omega,by omega,pr,ps,by omega,?_⟩
    intro k rk ks tk
    exact Nat.le_of_not_gt fun hk =>
      no k (by omega) (by omega) ⟨tk,Or.inr (Or.inr hk)⟩
  · have small : Short V a b D.K (D.w-1) := by
      intro i j ai jb ij
      have h : ¬ D.w ≤ D.K.d i j := fun z => ex ⟨i,j,ai,jb,ij,z⟩
      omega
    have shortO : Short V a b D.O (D.w-1) :=
      fun i j ai jb ij => Nat.le_trans (D.sub i j) (small i j ai jb ij)
    obtain ⟨u,v,au,uv,vb',pu,pv,dist⟩ :=
      trim va vb ab shortO (by omega)
    have mid : ∀ i, a < i → i < b → V i → Low D T i := by
      rintro i hi hj ⟨ti,e⟩
      rcases e with ea|eb|e
      · omega
      · omega
      · exact ⟨ti,e⟩
    exfalso
    refine fail T u v (by omega) (mid u au (by omega) pu)
      (mid v (by omega) vb' pv) ?_ (by omega)
    rintro i j ui jv ⟨⟨ti,li⟩,⟨tj,lj⟩,ij,none⟩
    apply small i j (by omega) (by omega)
    exact ⟨⟨ti,.inr (.inr li)⟩,⟨tj,.inr (.inr lj)⟩,ij,
      fun k ik kj vk => none k ik kj (mid k (by omega) (by omega) vk)⟩

theorem leafDone {D : Node} (one : D.w = 1) (big : Large D) : Success D := by
  apply reduce big
  intro T a b ab p q s lg
  have o : Short (Low D T) a b D.O 0 := by
    intro i j ai jb ij
    have l := D.sub i j
    have u := s i j ai jb ij
    omega
  obtain ⟨_,_,_,_,h,l⟩ := threshold p q ab o (u:=1) (by omega) (by omega)
  omega

#print axioms reduce
#print axioms leafDone

theorem forkDone {D A B : Node} (big : Large D) (f : Fork D A B)
    (left : Success A) (right : Success B) : Success D := by
  apply reduce big
  intro T a b ab p q s lg
  have h := f.half
  have eq := f.eq
  have pos := A.wt
  have wt := D.tw
  have o : Short (Low D T) a b D.O (D.w-1) :=
    fun i j ai jb ij => Nat.le_trans (D.sub i j) (s i j ai jb ij)
  have sa : Short (Low D T) a b A.I (2*A.w) := by
    intro i j ai jb ij
    have u := f.left i j
    have v := s i j ai jb ij
    omega
  have sb : Short (Low D T) a b B.I (2*B.w) := by
    intro i j ai jb ij
    have u := f.right i j
    have v := s i j ai jb ij
    omega
  obtain ⟨j,aj,jb,r,di,dj⟩ :=
    threshold p q ab o (u:=40*A.w) (by omega) (by omega)
  have far := f.out a j p.2 r.2 di (by omega)
  have fees : ∀ i, Low D T i → A.p i ≤ 3*A.w ∧ B.p i ≤ 3*B.w := by
    intro i li
    have v := li.2
    have u := f.bill i
    omega
  obtain ⟨u,v,au,uv,vj,pu,pv,high,allB⟩ :=
    right _ a j (by omega) p r (sb.sub (by omega) jb) (fees a p).2 (fees j r).2 (by omega)
  obtain ⟨l,ul,lv,pl,yi,yj⟩ :=
    threshold pu pv uv (sb.sub au (by omega : v ≤ b))
      (u:=40*A.w) (by omega) (by omega)
  have inner := f.mid u l pu.2 pl.2 yi (by omega)
  obtain ⟨z,t,uz,zt,tl,pz,_,_,allA⟩ :=
    left _ u l (by omega) pu pl (sa.sub au (by omega)) (fees u pu).1 (fees l pl).1 inner
  have qa := allA z (by omega) zt pz
  have qb := allB z uz (by omega) pz
  have ef := f.score
  have cost := f.bill z
  have strict := pz.2
  omega

inductive Certified : Node → Prop
| reserve {D} (safe : Reserve D) : Certified D
| leaf {D} (one : D.w = 1) (check : Large D) : Certified D
| branch {D A B} (check : Large D) (pair : Fork D A B)
    (left : Certified A) (right : Certified B) : Certified D

theorem displacement {D : Node} (h : Certified D) : Success D := by
  induction h with
  | reserve safe => exact reserveDone safe
  | leaf one check => exact leafDone one check
  | branch check pair _ _ ha hb => exact forkDone check pair ha hb

theorem rootCharge {D : Node} (h : Certified D) (b : Nat)
    (s : ∀ i, i < b → D.I.d i (i+1) ≤ 2*D.w)
    (p : D.p 0 ≤ 3*D.w) (q : D.p b ≤ 3*D.w) (lg : 40*D.w ≤ D.O.d 0 b) :
    ∃ k, k ≤ b ∧ D.t ≤ D.p k := by
  have steps : Short (fun _ => True) 0 b D.I (2*D.w) := by
    rintro i j _ jb ⟨_,_,ij,no⟩
    have e : j = i+1 := by
      refine Classical.byContradiction fun h' => ?_
      exact no (i+1) (by omega) (by omega) trivial
    subst j
    exact s i (by omega)
  obtain ⟨i,j,_,ij,jb,_,_,_,high⟩ :=
    displacement h _ 0 b (by omega) trivial trivial steps p q lg
  exact ⟨i,by omega,high i (by omega) ij trivial⟩

#print axioms forkDone
#print axioms displacement
#print axioms rootCharge

end
end Phase6B.Displace
