import Semantic

/- Finite density increment for two disjoint supports. Arithmetic in N only. -/
namespace Phase6B.Wring
open Classical Phase6B.Semantic
noncomputable section

variable {X Y Z : Type}

def Improves (m z k w : Nat) := m ≤ 4096*k ∧ 513*m*w ≤ 512*k*z

theorem thin {m l r k a : Nat} (mass : m ≤ 8*k) (thin : 16*a ≤ l) :
    Improves m (l*r) k (a*r) := by
  have h := Nat.mul_le_mul_right a mass
  have g := Nat.mul_le_mul_left k thin
  have u : m*a ≤ 8*(k*a) := by simpa [Nat.mul_assoc] using h
  have v : 16*(k*a) ≤ k*l := by simpa only [Nat.mul_left_comm k 16 a] using g
  have w : 513*(m*a) ≤ 512*(k*l) := by omega
  refine ⟨by omega, ?_⟩
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right r w

theorem no_good_cell {m z k w : Nat} (h : ¬ Improves m z k w) :
    4096*(k*z) ≤ m*z + 4104*(m*w) := by
  by_cases small : m ≤ 4096*k
  · have q : ¬513*m*w ≤ 512*k*z := fun r => h ⟨small,r⟩
    rw [Nat.mul_assoc,Nat.mul_assoc] at q
    omega
  · have aux := Nat.mul_le_mul_right z (Nat.le_of_lt (Nat.not_le.mp small))
    rw [Nat.mul_assoc] at aux
    omega

theorem three_cells {m z a b c u v w : Nat} (pm : 0 < m) (pz : 0 < z)
    (allm : m=a+b+c) (miss : 256*(u+v+w) ≤ 255*z) :
    Improves m z a u ∨ Improves m z b v ∨ Improves m z c w := by
  apply Classical.byContradiction
  intro no
  have h1 := no_good_cell (m:=m) (z:=z) (k:=a) (w:=u) (fun h => no (.inl h))
  have h2 := no_good_cell (m:=m) (z:=z) (k:=b) (w:=v) (fun h => no (.inr (.inl h)))
  have h3 := no_good_cell (m:=m) (z:=z) (k:=c) (w:=w) (fun h => no (.inr (.inr h)))
  have eq : m*z=a*z+b*z+c*z := by rw [allm, Nat.add_mul,Nat.add_mul]
  have aux := Nat.mul_le_mul_left m miss
  rw [Nat.mul_left_comm m 256,Nat.mul_left_comm m 255,Nat.mul_add m,Nat.mul_add m] at aux
  have pos := Nat.mul_pos pm pz
  omega

theorem product_miss {l r u v a b : Nat} (le : l ≤ 16*u) (re : r ≤ 16*v)
    (hl : u+a=l) (hr : v+b=r) :
    256*(u*b+a*v+a*b) ≤ 255*(l*r) := by
  have h := Nat.mul_le_mul le re
  have eq : 16*u*(16*v) = 256*(u*v) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm u 16,← Nat.mul_assoc]
  rw [eq] at h
  have total : l*r=u*v+u*b+(a*v+a*b) := by
    rw [← hl,← hr,Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

structure Covers (f : X → Y) (g : X → Z)
    (xs : List X) (ys : List Y) (zs : List Z) : Prop where
  left : ∀ x ∈ xs, f x ∈ ys
  right : ∀ x ∈ xs, g x ∈ zs

def Witness (f : X → Y) (g : X → Z) (xs : List X) :=
  ∃ (p : Y → Prop) (q : Z → Prop),
    (∀ x ∈ xs, p (f x) → ¬ q (g x)) ∧
    xs.length ≤ 8*(select xs (fun x => p (f x))).length ∧
    xs.length ≤ 8*(select xs (fun x => q (g x))).length

theorem both_miss (xs : List X) (p q : X → Prop)
    (h : ∀ x ∈ xs, p x → ¬ q x) :
    xs.length = (select xs p).length + (select xs q).length +
     (select xs (fun x => ¬ p x ∧ ¬ q x)).length := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    have e := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have d := h x List.mem_cons_self
    rw [List.length_cons,sel_cons,sel_cons,sel_cons]
    by_cases hp : p x <;> by_cases hq : q x <;>
      simp only [hp,hq,not_true_eq_false,not_false_eq_true,
        true_and,false_and,if_true,if_false,List.length_cons] <;> first | exact False.elim (d hp hq) | omega

theorem shrink_one {f : X → Y} {g : X → Z} {xs : List X} {ys : List Y} {zs : List Z}
    (px : 0 < xs.length) (cv : Covers f g xs ys zs) (wi : Witness f g xs) :
    ∃ (rs : List X) (ls : List Y) (ts : List Z),
      rs.Sublist xs ∧ Covers f g rs ls ts ∧
      Improves xs.length (ys.length*zs.length) rs.length (ls.length*ts.length) := by
  obtain ⟨p,q,dis,hp,hq⟩ := wi
  let a := select ys p
  let b := select zs q
  let u := select ys (fun y => ¬ p y)
  let v := select zs (fun z => ¬ q z)
  let l := select xs (fun x => p (f x))
  let r := select xs (fun x => q (g x))
  let o := select xs (fun x => ¬ p (f x) ∧ ¬ q (g x))
  have ca : ∀ x ∈ l, f x ∈ a := by
    intro x hx
    obtain ⟨m,h⟩ := sel_mem.mp hx
    exact sel_mem.mpr ⟨cv.left x m,h⟩
  have cb : ∀ x ∈ r, g x ∈ b := by
    intro x hx
    obtain ⟨m,h⟩ := sel_mem.mp hx
    exact sel_mem.mpr ⟨cv.right x m,h⟩
  by_cases h1 : 16*a.length ≤ ys.length
  · refine ⟨l,a,zs,List.filter_sublist,⟨ca,?_⟩,thin hp h1⟩
    exact fun x hx => cv.right x (sel_mem.mp hx).1
  by_cases h2 : 16*b.length ≤ zs.length
  · refine ⟨r,ys,b,List.filter_sublist,⟨?_,cb⟩,?_⟩
    · exact fun x hx => cv.left x (sel_mem.mp hx).1
    · rw [Nat.mul_comm ys.length zs.length,Nat.mul_comm ys.length b.length]
      exact thin hq h2
  have miss := product_miss (Nat.le_of_lt (Nat.not_le.mp h1))
    (Nat.le_of_lt (Nat.not_le.mp h2)) (split_len ys p) (split_len zs q)
  have len : xs.length=l.length+r.length+o.length :=
    both_miss xs (fun x => p (f x)) (fun x => q (g x)) dis
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs (List.ne_nil_of_length_pos px)
  have pos := Nat.mul_pos (List.length_pos_of_mem (cv.left _ hx))
    (List.length_pos_of_mem (cv.right _ hx))
  rcases three_cells px pos len miss with h|h|h
  · refine ⟨l,a,v,List.filter_sublist,⟨ca,?_⟩,h⟩
    intro y hy
    obtain ⟨m,t⟩ := sel_mem.mp hy
    exact sel_mem.mpr ⟨cv.right y m,dis y m t⟩
  · refine ⟨r,u,b,List.filter_sublist,⟨?_,cb⟩,h⟩
    intro y hy
    obtain ⟨m,t⟩ := sel_mem.mp hy
    exact sel_mem.mpr ⟨cv.left y m,fun w => dis y m w t⟩
  · refine ⟨o,u,v,List.filter_sublist,⟨?_,?_⟩,h⟩
    · intro y hy
      obtain ⟨m,t,_⟩ := sel_mem.mp hy
      exact sel_mem.mpr ⟨cv.left y m,t⟩
    · intro y hy
      obtain ⟨m,_,t⟩ := sel_mem.mp hy
      exact sel_mem.mpr ⟨cv.right y m,t⟩

#print axioms three_cells
#print axioms shrink_one

theorem climb {m z k w b t : Nat} (step : Improves m z k w) (pos : 0<w)
    (h : 513^t*k ≤ 512^t*w*b) : 513^(t+1)*m ≤ 512^(t+1)*z*b := by
  have l := Nat.mul_le_mul_left (513^t) step.2
  have r := Nat.mul_le_mul_right (512*z) h
  have a : 513^(t+1)*m*w ≤ 512*(513^t*k)*z := by
    simpa only [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using l
  have c : 512*(513^t*k)*z ≤ 512^(t+1)*z*b*w := by
    simpa only [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using r
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans a c) pos

def Fibers (f : X → Y) (g : X → Z) (xs : List X) (b : Nat) :=
  ∀ y z, (select xs (fun x => f x=y ∧ g x=z)).length ≤ b

theorem under_cap {f : X → Y} {g : X → Z} {xs : List X} {ys : List Y} {zs : List Z}
    {b : Nat} (cv : Covers f g xs ys zs) (fb : Fibers f g xs b) :
    xs.length ≤ ys.length*zs.length*b := by
  let tags := ys.flatMap fun y => zs.map (fun z => (y,z))
  have sz : tags.length=ys.length*zs.length :=
    block_len ys (fun y => zs.map (fun z => (y,z))) zs.length (fun _ _ => List.length_map _)
  rw [← sz]
  apply cover_len xs tags (fun j x => f x=j.1 ∧ g x=j.2) b
  · intro x hx
    exact ⟨(f x,g x),List.mem_flatMap.mpr ⟨f x,cv.left _ hx,
      List.mem_map.mpr ⟨g x,cv.right _ hx,rfl⟩⟩,rfl,rfl⟩
  · exact fun j _ => fb j.1 j.2

theorem density_bound {f : X → Y} {g : X → Z} {b m : Nat} (pos : 0<m)
    (t : Nat) (xs : List X) (ys : List Y) (zs : List Z)
    (cv : Covers f g xs ys zs) (fb : Fibers f g xs b)
    (wi : ∀ rs : List X, rs.Sublist xs → m≤rs.length → Witness f g rs)
    (mass : 4096^t*m ≤ xs.length) :
    513^t*xs.length ≤ 512^t*(ys.length*zs.length)*b := by
  induction t generalizing xs ys zs with
  | zero => simpa using under_cap cv fb
  | succ t ih =>
    have pm := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide : 0<4096)) pos) mass
    have ge := Nat.le_trans (Nat.le_mul_of_pos_left m
      (Nat.pow_pos (by decide : 0<4096) (n:=t+1))) mass
    obtain ⟨rs,ls,ts,sub,rc,rh⟩ := shrink_one pm cv (wi xs (List.Sublist.refl _) ge)
    have more : 4096^t*m ≤ rs.length := by
      have h := Nat.le_trans mass rh.1
      rw [Nat.pow_succ,Nat.mul_comm _ 4096,Nat.mul_assoc] at h
      exact Nat.le_of_mul_le_mul_left h (by decide)
    have p' := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide : 0<4096)) pos) more
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil rs (List.ne_nil_of_length_pos p')
    have den := Nat.mul_pos (List.length_pos_of_mem (rc.left _ hx))
      (List.length_pos_of_mem (rc.right _ hx))
    apply climb rh den
    apply ih rs ls ts rc _ (fun s hs => wi s (hs.trans sub)) more
    intro y z
    have ss : (select rs (fun x => f x=y ∧ g x=z)).Sublist
              (select xs (fun x => f x=y ∧ g x=z)) := sub.filter _
    exact Nat.le_trans ss.length_le (fb y z)

#print axioms density_bound

end
end Phase6B.Wring
