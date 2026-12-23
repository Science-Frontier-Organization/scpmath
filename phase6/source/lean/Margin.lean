import Triangle
import Wring

/- From Hamming ball bounds and an upper bound for the multiplicity of
   the half supports to the disjoint-list density inequality. -/
namespace Phase6B.Margin
open Classical Phase6B.Semantic Phase6B.Triangle Phase6B.Wring
noncomputable section

variable {X I : Type}

def cnt (xs : List X) (P : X → Prop) := (select xs P).length

theorem cnt_cons (x : X) (xs : List X) (P : X → Prop) :
    cnt (x::xs) P = (if P x then 1 else 0) + cnt xs P := by
  unfold cnt
  rw [sel_cons]
  split <;> simp [Nat.add_comm]

theorem cnt_mono (xs : List X) {p q : X → Prop}
    (h : ∀ x ∈ xs, p x → q x) : cnt xs p ≤ cnt xs q := by
  induction xs with
  | nil => simp [cnt,select]
  | cons x xs ih =>
    rw [cnt_cons,cnt_cons]
    apply Nat.add_le_add _ (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
    by_cases hp : p x
    · simp [hp,h x List.mem_cons_self hp]
    · simp [hp]

theorem cnt_or (xs : List X) (p q : X → Prop) (dis : ∀ x ∈ xs, p x → ¬ q x) :
    cnt xs (fun x => p x ∨ q x) = cnt xs p + cnt xs q := by
  induction xs with
  | nil => simp [cnt,select]
  | cons x xs ih =>
    rw [cnt_cons,cnt_cons,cnt_cons,ih (fun y hy => dis y (List.mem_cons_of_mem _ hy))]
    by_cases hp : p x <;> by_cases hq : q x
    · exact False.elim (dis x List.mem_cons_self hp hq)
    all_goals simp [hp,hq] <;> omega

def total (xs : List X) (w : X → Nat) := (xs.map w).sum

theorem tot_cons (x : X) (xs : List X) (w : X → Nat) :
    total (x::xs) w = w x + total xs w := by simp [total]

theorem tot_linear (xs : List X) (w v : X → Nat) :
    total xs (fun x => w x + v x) = total xs w + total xs v := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [tot_cons,tot_cons,tot_cons,ih]; omega

theorem tot_ind (xs : List X) (p : X → Prop) :
    total xs (fun x => if p x then 1 else 0) = cnt xs p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [tot_cons,cnt_cons,ih]

theorem double_count (xs : List X) (is : List I) (p : X → I → Prop) :
    total xs (fun x => cnt is (p x)) =
    total is (fun i => cnt xs (fun x => p x i)) := by
  induction xs with
  | nil =>
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [tot_cons,← ih]
      rfl
  | cons x xs ih =>
    rw [tot_cons,ih]
    have e : (fun i => cnt (x::xs) (fun y => p y i)) =
             (fun i => (if p x i then 1 else 0) + cnt xs (fun y => p y i)) := by
      funext i
      rw [cnt_cons]
    rw [e,tot_linear,tot_ind]

theorem tot_le {a b : Nat} (xs : List X) (v : X → Nat)
    (h : ∀ x ∈ xs, a*v x ≤ b) :
    a*total xs v ≤ b*xs.length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [tot_cons,Nat.mul_add,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm _ b]
    exact Nat.add_le_add (h _ List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem mark (xs : List X) (w : X → Nat) (k : Nat) :
    (k+1)*(xs.length-cnt xs (fun x => w x ≤ k)) ≤ total xs w := by
  induction xs with
  | nil => simp [total,cnt,select]
  | cons x xs ih =>
    rw [tot_cons,cnt_cons,List.length_cons]
    split
    · rw [Nat.add_comm 1, Nat.succ_sub_succ_eq_sub]
      omega
    · have f : xs.length+1-cnt xs (fun x => w x ≤ k) ≤
           (xs.length-cnt xs (fun x => w x ≤ k))+1 := by omega
      have h := Nat.mul_le_mul_left (k+1) f
      rw [Nat.mul_add,Nat.mul_one] at h
      rw [Nat.zero_add]
      omega

/- Number of rows substantially nearer than half distance to a given
   centre on the chosen coordinates. -/
theorem many_near (xs : List X) (is : List I) (p : X → I → Prop)
    (pos : 0 < is.length)
    (h : ∀ i ∈ is, 12*cnt xs (fun x => p x i) ≤ 5*xs.length) :
    xs.length ≤ 11*cnt xs (fun x => cnt is (p x) ≤ 11*is.length/24) := by
  let w := fun x => cnt is (p x)
  let k := 11*is.length/24
  let c := cnt xs (fun x => w x ≤ k)
  have ub : 12*total xs w ≤ 5*xs.length*is.length := by
    unfold w
    rw [double_count]
    exact tot_le is _ h
  have near : 11*is.length ≤ 24*(k+1) := by unfold k; omega
  have m0 := Nat.mul_le_mul_right (xs.length-c) near
  rw [Nat.mul_assoc 24] at m0
  have m1 := mark xs w k
  change (k+1)*(xs.length-c) ≤ total xs w at m1
  have bound : 11*is.length*(xs.length-c) ≤ 10*xs.length*is.length := by
    rw [Nat.mul_assoc 10]
    rw [Nat.mul_assoc 5] at ub
    omega
  have f : 11*(xs.length-c) ≤ 10*xs.length := by
    apply Nat.le_of_mul_le_mul_right _ pos
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bound
  change xs.length ≤ 11*c
  omega

def Cap (xs : List X) (P : X → I → Bool) (b : Nat) :=
  ∀ a, cnt xs (fun x => P x=a) ≤ b

def threshold (n b m : Nat) :=
  ∀ l, l≤n → n≤3*l → 11*(volume l (11*l/24)*2^(n-l)*b)<m

#print axioms double_count
#print axioms many_near
theorem tagged_bound {Y : Type} (xs rs : List X) (inc : rs.Sublist xs)
    (P : X → I → Bool) (b : Nat) (cap : Cap xs P b)
    (ys : List Y) (p : Y → X → Prop)
    (cov : ∀ x ∈ rs, ∃ i ∈ ys, p i x)
    (agree : ∀ y ∈ ys, ∀ x ∈ rs, ∀ z ∈ rs, p y x → p y z → P x=P z) :
    rs.length ≤ ys.length * b := by
  apply cover_len rs ys p b cov
  intro y hy
  by_cases h : ∃ x ∈ rs, p y x
  · obtain ⟨x,hx,px⟩ := h
    have hc := cnt_mono rs (p:=p y) (q:=fun z => P z=P x)
        (fun z hz pz => agree y hy z hz x hx pz px)
    have hsub : (select rs (fun z => P z=P x)).Sublist
        (select xs (fun z => P z=P x)) := inc.filter _
    exact Nat.le_trans hc (Nat.le_trans hsub.length_le (cap (P x)))
  · have e : select rs (p y)=[] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro z hz
      exact h ⟨z,sel_mem.mp hz⟩)
    simp [e]

theorem near_cap [DecidableEq I] (coords : List I) (full : ∀ i, i ∈ coords)
    (xs : List X) (P : X → I → Bool) (b : Nat) (cap : Cap xs P b)
    (F : I → Prop) (center : I → Bool) (k : Nat)
    (ndi : (select coords F).Nodup) :
    cnt xs (fun x => cnt (select coords F) (fun i => P x i ≠ center i) ≤ k)
      ≤ volume (cnt coords F) k * 2^(coords.length-cnt coords F)*b := by
  let J := select coords F
  let K := select coords (fun i => ¬ F i)
  let T := budgetMasks J k
  let V := vectors K.length
  let tags := T.flatMap fun t => V.map (fun v => (t,v))
  let D := fun x => select J (fun i => P x i ≠ center i)
  let rows := select xs (fun x => (D x).length ≤ k)
  let ok := fun (a : List I × List Bool) x =>
    (∀ i, i ∈ D x ↔ i ∈ a.1) ∧ K.map (P x)=a.2
  have size : tags.length=volume (cnt coords F) k*2^(coords.length-cnt coords F) := by
    have h0 : J.length+K.length=coords.length := split_len coords F
    have h1 := block_len T (fun t => V.map (fun v => (t,v))) V.length
      (fun _ _ => List.length_map _)
    have e1 : T.length = volume J.length k := budget_len _ _
    have e2 : V.length=2^K.length := vectors_len _
    change tags.length=volume J.length k*2^(coords.length-J.length)
    unfold tags
    rw [h1,e1,e2,show coords.length-J.length=K.length by omega]
  rw [← size]
  change rows.length ≤ tags.length*b
  apply tagged_bound xs rows List.filter_sublist P b cap tags ok
  · intro x hx
    have small : (D x).length ≤ k := (sel_mem.mp hx).2
    have inc : D x ⊆ J := fun _ h => (sel_mem.mp h).1
    obtain ⟨mask,mem,good⟩ := masks_complete J ndi _ inc small
    refine ⟨(mask,K.map (P x)),List.mem_flatMap.mpr
      ⟨mask,mem,List.mem_map.mpr ⟨_,?_,rfl⟩⟩,good,rfl⟩
    exact vectors_mem.mpr (List.length_map _)
  · intro y _ x _ z _ hx hz
    funext i
    by_cases h : F i
    · have hj : i ∈ J := sel_mem.mpr ⟨full i,h⟩
      have e : P x i ≠ center i ↔ P z i ≠ center i := by
        have e0 := (hx.1 i).trans (hz.1 i).symm
        unfold D at e0
        simpa only [sel_mem,hj,true_and] using e0
      cases e1 : P x i <;> cases e2 : P z i <;> cases e3 : center i <;>
        simp [e1,e2,e3] at e ⊢
    · exact List.map_inj_left.mp (hx.2.trans hz.2.symm) i
        (sel_mem.mpr ⟨full i,h⟩)

#print axioms near_cap

def Bad (xs : List X) (P : X → I → Bool) (i : I) :=
  12*cnt xs (fun x => P x i=true) ≤ 5*xs.length ∨
  7*xs.length ≤ 12*cnt xs (fun x => P x i=true)

theorem few_bad [DecidableEq I] (coords : List I) (nd : coords.Nodup)
    (full : ∀ i, i ∈ coords) (pos : 0 < coords.length)
    (xs : List X) (P : X → I → Bool) (b : Nat) (cap : Cap xs P b)
    (limit : threshold coords.length b xs.length) :
    3*cnt coords (Bad xs P)<coords.length := by
  let F := Bad xs P
  let is := select coords F
  apply Classical.byContradiction
  intro no
  have high : coords.length ≤ 3*is.length := Nat.le_of_not_gt no
  let center := fun i => decide (7*xs.length ≤ 12*cnt xs (fun x => P x i=true))
  have rate : ∀ i ∈ is, 12*cnt xs (fun x => P x i≠center i) ≤ 5*xs.length := by
    intro i hi
    have f : Bad xs P i := (sel_mem.mp hi).2
    unfold Bad at f
    by_cases h : 7*xs.length ≤ 12*cnt xs (fun x => P x i=true)
    · have hl := split_len xs (fun x => P x i=true)
      have he : center i=true := decide_eq_true h
      rw [he]
      change 12*cnt xs (fun x => ¬ P x i=true) ≤ 5*xs.length
      unfold cnt at h ⊢
      omega
    · have he : center i=false := decide_eq_false h
      have ex : (fun x => P x i≠center i) = (fun x => P x i=true) := by
        funext x
        rw [he]
        cases P x i <;> simp
      rw [ex]
      omega
  have near := many_near xs is _ (by omega) rate
  have cf := near_cap coords full xs P b cap F center
     (11*is.length/24) (sel_nd nd _)
  have ll : is.length ≤ coords.length := List.filter_sublist.length_le
  have q := limit is.length ll high
  exact Nat.not_le_of_gt q (Nat.le_trans near (Nat.mul_le_mul_left 11 cf))

theorem cover3 (is : List I) (p q r : I → Prop)
    (h : ∀ i ∈ is, p i ∨ q i ∨ r i) :
    is.length ≤ cnt is p + cnt is q + cnt is r := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have u := h i List.mem_cons_self
    have v := ih (fun j hm => h j (List.mem_cons_of_mem _ hm))
    rw [List.length_cons,cnt_cons,cnt_cons,cnt_cons]
    split <;> split <;> split <;> first | omega | simp_all

def union (f g : X → I → Bool) (x : X) (i : I) := f x i || g x i

def apart (xs : List X) (f g : X → I → Bool) :=
  ∀ x ∈ xs, ∀ i, f x i=true → g x i≠true

theorem union_count {xs : List X} {f g : X → I → Bool} (h : apart xs f g) (i : I) :
    cnt xs (fun x => union f g x i=true) =
      cnt xs (fun x => f x i=true) + cnt xs (fun x => g x i=true) := by
  simp only [union,Bool.or_eq_true]
  exact cnt_or xs _ _ (fun x hx => h x hx i)

theorem rich [DecidableEq I] (coords : List I) (nd : coords.Nodup)
    (full : ∀ i, i ∈ coords) (pos : 0 < coords.length)
    (xs : List X) (A B C : X → I → Bool) (b : Nat)
    (ab : apart xs A B) (ac : apart xs A C) (bc : apart xs B C)
    (cab : Cap xs (union A B) b) (cac : Cap xs (union A C) b)
    (cbc : Cap xs (union B C) b) (h : threshold coords.length b xs.length) :
    Witness A B xs := by
  have u := few_bad coords nd full pos xs _ b cab h
  have v := few_bad coords nd full pos xs _ b cac h
  have w := few_bad coords nd full pos xs _ b cbc h
  have found : ∃ i, ¬ (Bad xs (union A B) i ∨ Bad xs (union A C) i ∨
                        Bad xs (union B C) i) := by
    apply Classical.byContradiction
    intro no
    have z := cover3 coords (Bad xs (union A B)) (Bad xs (union A C))
        (Bad xs (union B C)) (fun i _ => Classical.byContradiction (fun n => no ⟨i,n⟩))
    omega
  obtain ⟨i,hi⟩ := found
  refine ⟨fun a => a i=true,fun a => a i=true,fun x hx => ab x hx i,?_⟩
  unfold Bad at hi
  rw [union_count ab,union_count ac,union_count bc] at hi
  change xs.length ≤ 8*cnt xs (fun x => A x i=true) ∧
         xs.length ≤ 8*cnt xs (fun x => B x i=true)
  omega

#print axioms rich

theorem cap_sub {xs rs : List X} {P : X → I → Bool} {b : Nat}
    (cap : Cap xs P b) (sub : rs.Sublist xs) : Cap rs P b := by
  intro y
  have h : (select rs (fun x => P x=y)).Sublist (select xs (fun x => P x=y)) := sub.filter _
  exact Nat.le_trans h.length_le (cap y)

theorem apart_sub {xs rs : List X} {f g : X → I → Bool}
    (h : apart xs f g) (sub : rs.Sublist xs) : apart rs f g :=
  fun x hx => h x (sub.subset hx)

theorem partition_count [DecidableEq I] (coords : List I) (nd : coords.Nodup)
    (full : ∀ i, i ∈ coords) (pos : 0 < coords.length)
    (xs : List X) (A B C : X → I → Bool) (b : Nat)
    (ab : apart xs A B) (ac : apart xs A C) (bc : apart xs B C)
    (cab : Cap xs (union A B) b) (cac : Cap xs (union A C) b)
    (cbc : Cap xs (union B C) b)
    (m t : Nat) (pm : 0<m) (h : threshold coords.length b m)
    (ls rs : List (I → Bool)) (cv : Covers A B xs ls rs) (mass : 4096^t*m ≤ xs.length) :
    513^t*xs.length ≤ 512^t*(ls.length*rs.length)*b := by
  have fb : Fibers A B xs b := by
    intro y z
    let yz := fun i => y i || z i
    apply Nat.le_trans _ (cab yz)
    apply cnt_mono
    intro x _ hx
    unfold union yz
    rw [hx.1,hx.2]
  apply density_bound pm t xs ls rs cv fb _ mass
  intro rows hr large
  apply rich coords nd full pos rows A B C b (apart_sub ab hr) (apart_sub ac hr)
    (apart_sub bc hr) (cap_sub cab hr) (cap_sub cac hr) (cap_sub cbc hr)
  exact fun l le hi => Nat.lt_of_lt_of_le (h l le hi) large

#print axioms partition_count

end
end Phase6B.Margin
