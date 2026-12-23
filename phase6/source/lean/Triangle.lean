import Semantic

/- A GF(2) interpolation bound for ordered sets separated by conjunctions.
   We count the moment vectors directly. No polynomial or real analysis library
   is required. Semantic supplies list and binomial-enumeration facts only. -/
namespace Phase6B.Triangle
open Classical Phase6B.Semantic
noncomputable section

variable {X I : Type}

def vectors : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((vectors n).map (false :: ·)) ++ ((vectors n).map (true :: ·))

theorem vectors_len (n : Nat) : (vectors n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vectors, ih, Nat.pow_succ,Nat.mul_two]

theorem vectors_mem {w : List Bool} {n : Nat} : w ∈ vectors n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [vectors]
  | succ n ih =>
    cases w with
    | nil => simp [vectors]
    | cons b w => cases b <;> simp [vectors, ih]

theorem vectors_nd (n : Nat) : (vectors n).Nodup := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    rw [vectors]
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr ?_, List.pairwise_map.mpr ?_, ?_⟩
    · exact ih.imp (fun {a b} h e => h (List.cons.inj e).2)
    · exact ih.imp (fun {a b} h e => h (List.cons.inj e).2)
    · intro u hu v hv e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      simp at e

def budgetMasks (coords : List I) (k : Nat) :=
  (List.range (k+1)).flatMap (fun j => picks j coords)

def volume (n k : Nat) := ((List.range (k+1)).map (choose n)).sum

theorem budget_len (coords : List I) (k : Nat) :
    (budgetMasks coords k).length = volume coords.length k := by
  unfold budgetMasks volume
  generalize List.range (k + 1) = l
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.flatMap_cons,List.length_append,picks_len,
      List.map_cons,List.sum_cons,ih]

theorem masks_complete [DecidableEq I] (coords : List I) (nd : coords.Nodup)
    {k : Nat} (J : List I) (sub : J ⊆ coords) (size : J.length ≤ k) :
    ∃ K ∈ budgetMasks coords k, ∀ i, i ∈ J ↔ i ∈ K := by
  have sj : distinct J ⊆ J := fun _ h => distinct_mem.mp h
  have nj := distinct_nd J
  have lj := list_bound nj sj
  obtain ⟨K,hK,inc⟩ := picks_find nj (List.Subset.trans sj sub)
  have ⟨nk,lk,_⟩ := picks_good nd hK
  refine ⟨K, List.mem_flatMap.mpr ⟨(distinct J).length,
    List.mem_range.mpr (by omega), hK⟩, ?_⟩
  intro i
  refine ⟨fun hi => ?_,fun hi => sj (inc hi)⟩
  apply Classical.byContradiction
  intro no
  have larger : i::K ⊆ distinct J := List.cons_subset.mpr ⟨distinct_mem.mpr hi,inc⟩
  have contra := list_bound (List.nodup_cons.mpr ⟨no,nk⟩) larger
  simp only [List.length_cons] at contra
  omega

def moment : List X → List Bool → (X → Bool) → Bool
  | x::xs, b::bs, f => (b && f x) ^^ moment xs bs f
  | _,_,_ => false

theorem xor_mix (xs : List X) (bs : List Bool) (f g : X → Bool) :
    moment xs bs (fun x => f x ^^ g x) = (moment xs bs f ^^ moment xs bs g) := by
  induction xs generalizing bs with
  | nil => simp [moment]
  | cons x xs ih =>
    cases bs with
    | nil => simp [moment]
    | cons b bs =>
      simp only [moment, ih]
      cases b <;> cases f x <;> cases g x <;> cases moment xs bs f <;>
        cases moment xs bs g <;> rfl

def mono (val : I → X → Bool) (P : List I) (x : X) : Bool :=
  P.all fun i => val i x

def lit (val : I → X → Bool) (P : List (I × Bool)) (x : X) : Bool :=
  P.all fun i => val i.1 x == i.2

def profile (coords : List I) (k : Nat) (val : I → X → Bool)
    (xs : List X) (bs : List Bool) :=
  (budgetMasks coords k).map fun P => moment xs bs (mono val P)

theorem profile_congr [DecidableEq I] {coords : List I} (nd : coords.Nodup)
    {k : Nat} {val : I → X → Bool} {xs : List X} {as bs : List Bool}
    (e : profile coords k val xs as = profile coords k val xs bs)
    (P : List I) (sub : P ⊆ coords) (size : P.length ≤ k) :
    moment xs as (mono val P) = moment xs bs (mono val P) := by
  obtain ⟨K,hk,ek⟩ := masks_complete coords nd P sub size
  have eq : mono val P = mono val K := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [mono,List.all_eq_true,ek]
  rw [eq]
  exact List.map_inj_left.mp e K hk

theorem signed_congr {k : Nat} {val : I → X → Bool} {xs : List X}
    {as bs : List Bool} (e : ∀ P : List I, P.length ≤ k →
      moment xs as (mono val P) = moment xs bs (mono val P))
    (L : List (I × Bool)) (P : List I) (size : L.length + P.length ≤ k) :
    moment xs as (fun x => lit val L x && mono val P x) =
    moment xs bs (fun x => lit val L x && mono val P x) := by
  induction L generalizing P with
  | nil =>
    simp only [List.length_nil] at size
    simpa [lit] using e P (by omega)
  | cons z L ih =>
    simp only [List.length_cons] at size
    obtain ⟨i,b⟩ := z
    have hh := ih (i::P) (by simp; omega)
    cases b with
    | true =>
      have eq : (fun x => lit val ((i,true)::L) x && mono val P x) =
          (fun x => lit val L x && mono val (i::P) x) := by
        funext x
        simp only [lit, mono, List.all_cons]
        cases val i x <;> simp
      rw [eq]; exact hh
    | false =>
      have eq : (fun x => lit val ((i,false)::L) x && mono val P x) =
          (fun x => (lit val L x && mono val P x) ^^ (lit val L x && mono val (i::P) x)) := by
        funext x
        simp only [lit, mono, List.all_cons]
        cases val i x <;> simp
      rw [eq, xor_mix,xor_mix,hh, ih P (by omega)]

#print axioms masks_complete
#print axioms signed_congr

theorem moment_zero {xs : List X} {f : X → Bool} (bs : List Bool)
    (h : ∀ x ∈ xs, f x = false) : moment xs bs f = false := by
  induction xs generalizing bs with
  | nil => rfl
  | cons x xs ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hh := ih bs (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp [moment,h x List.mem_cons_self,hh]

/- Reverse triangular order. Each certificate is true on its own row
   and false on the rows following it. -/
def Separates (val : I → X → Bool) (k : Nat)
    (cert : X → List (I × Bool)) (xs : List X) :=
  (∀ x ∈ xs, (cert x).length ≤ k ∧ lit val (cert x) x = true) ∧
  xs.Pairwise (fun x y => lit val (cert x) y = false)

theorem moment_distinguishes {xs : List X} {as bs : List Bool} {k : Nat}
    {val : I → X → Bool} {cert : X → List (I × Bool)}
    (h : Separates val k cert xs)
    (la : as.length = xs.length) (lb : bs.length = xs.length)
    (e : ∀ J : List I, J.length ≤ k → moment xs as (mono val J) =
                                          moment xs bs (mono val J)) : as = bs := by
  induction xs generalizing as bs with
  | nil => simp at la lb; rw [la,lb]
  | cons x xs ih =>
    cases as with
    | nil => simp at la
    | cons a as =>
      cases bs with
      | nil => simp at lb
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at la lb
        obtain ⟨hc, hp⟩ := h
        obtain ⟨k0, good⟩ := hc x List.mem_cons_self
        obtain ⟨blank, tail⟩ := List.pairwise_cons.mp hp
        have eq := signed_congr e (cert x) [] (by simpa)
        have eq' : moment (x::xs) (a::as) (lit val (cert x)) =
                   moment (x::xs) (b::bs) (lit val (cert x)) := by
          simpa [mono] using eq
        have q1 := moment_zero (xs:=xs) (f:=lit val (cert x)) as blank
        have q2 := moment_zero (xs:=xs) (f:=lit val (cert x)) bs blank
        simp only [moment,q1,q2,good,Bool.and_true,Bool.xor_false] at eq'
        subst b
        apply congrArg (a :: ·)
        apply ih ⟨(fun y hy => hc y (List.mem_cons_of_mem _ hy)),tail⟩ la lb
        intro J hJ
        exact Bool.xor_right_inj.mp (e J hJ)

theorem triangular_bound [DecidableEq I] (coords : List I)
    (nd : coords.Nodup) (full : ∀ i, i ∈ coords)
    (xs : List X) (val : I → X → Bool) (k : Nat) (cert : X → List (I × Bool))
    (h : Separates val k cert xs) : xs.length ≤ volume coords.length k := by
  let p := profile coords k val xs
  let n := volume coords.length k
  have inj : ∀ a ∈ vectors xs.length, ∀ b ∈ vectors xs.length, p a = p b → a=b := by
    intro a ha b hb e
    apply moment_distinguishes h (vectors_mem.mp ha) (vectors_mem.mp hb)
    intro J hJ
    exact profile_congr nd e J (fun {i} _ => full i) hJ
  have inc : ∀ a ∈ vectors xs.length, ∃ b ∈ vectors n, p a=b := by
    intro a _
    refine ⟨p a,vectors_mem.mpr ?_,rfl⟩
    simp only [p,profile,List.length_map,budget_len,n]
  have hj := cover_len (vectors xs.length) (vectors n) (fun i a => p a=i) 1 inc (by
    intro b _
    apply at_most_one _ (sel_nd (vectors_nd _) _)
    intro a ha c hc
    obtain ⟨ia,ea⟩ := sel_mem.mp ha
    obtain ⟨ic,ec⟩ := sel_mem.mp hc
    exact inj a ia c ic (ea.trans ec.symm))
  rw [vectors_len,vectors_len,Nat.mul_one] at hj
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hj

#print axioms moment_distinguishes
#print axioms triangular_bound

/- Split a label in a binary decision tree. The smaller child goes first
   and adds one tested bit. The total cost M is bounded by 4^M ≤ n^n. -/
theorem branch_arithmetic (a b : Nat) (h : b ≤ a) :
    (4*b)^b * a^a ≤ (a+b)^(a+b) := by
  have sq : 4*b*a ≤ (a+b)^2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk, Nat.pow_two]
    simp only [Nat.add_mul, Nat.mul_add,Nat.mul_assoc]
    have ke := Nat.mul_comm k b
    rw [ke]
    omega
  calc
    (4*b)^b * a^a = (4*b)^b * (a^b * a^(a-b)) := by
       rw [← Nat.pow_add, Nat.add_sub_of_le h]
    _ = (4*b*a)^b * a^(a-b) := by rw [← Nat.mul_assoc,← Nat.mul_pow]
    _ ≤ ((a+b)^2)^b * (a+b)^(a-b) :=
       Nat.mul_le_mul (Nat.pow_le_pow_left sq b)
         (Nat.pow_le_pow_left (Nat.le_add_right a b) (a-b))
    _ = (a+b)^(a+b) := by rw [← Nat.pow_mul,← Nat.pow_add]; congr 1; omega

abbrev Row (I X : Type) := X × List (I × Bool)
def weight : List (Row I X) → Nat
  | [] => 0
  | z::zs => z.2.length + weight zs

def earlier (val : I → X → Bool) (a b : Row I X) := lit val a.2 b.1 = false

def rowsOK (val : I → X → Bool) (ys : List (Row I X)) :=
  (∀ a ∈ ys, lit val a.2 a.1 = true) ∧ ys.Pairwise (earlier val)

structure TreeOK (val : I → X → Bool) (xs : List X) (ys : List (Row I X)) : Prop where
  len : ys.length = xs.length
  src : ∀ a ∈ ys, a.1 ∈ xs
  good : rowsOK val ys
  cost : 4^weight ys ≤ xs.length^xs.length

def stamped (P : List (I × Bool)) (a : Row I X) : Row I X := (a.1,P++a.2)

theorem weight_stamp (ys : List (Row I X)) (P : List (I × Bool)) :
    weight (ys.map (stamped P)) = ys.length*P.length + weight ys := by
  induction ys with
  | nil => simp [weight]
  | cons y ys ih =>
    rw [List.map_cons, weight, ih, List.length_cons,Nat.add_mul]
    simp only [stamped,List.length_append,Nat.one_mul,weight]
    omega

theorem weight_plus (us vs : List (Row I X)) :
    weight (us++vs) = weight us + weight vs := by
  induction us with
  | nil => simp [weight]
  | cons y ys ih => simp only [List.cons_append,weight,ih,Nat.add_assoc]

theorem stamp_lit (val : I → X → Bool) (P : List (I × Bool)) (a : Row I X) (x : X) :
    lit val (stamped P a).2 x = (lit val P x && lit val a.2 x) := by
  simp [stamped,lit]

theorem join_rows {val : I → X → Bool} {ys zs : List (Row I X)}
    (hy : rowsOK val ys) (hz : rowsOK val zs)
    {P : List (I × Bool)} (pos : ∀ a ∈ ys, lit val P a.1=true)
    (neg : ∀ a ∈ zs, lit val P a.1=false) :
    rowsOK val (ys.map (stamped P) ++ zs) := by
  refine ⟨?_,List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_,hz.2,?_⟩⟩
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      rw [stamp_lit]
      change (lit val P b.1 && lit val b.2 b.1)=true
      rw [pos b hb,hy.1 b hb]; rfl
    · exact hz.1 _ h
  · apply hy.2.imp
    intro u v h
    change lit val u.2 v.1=false at h
    change lit val (stamped P u).2 v.1=false
    rw [stamp_lit,h,Bool.and_false]
  · intro u hu v hv
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    unfold earlier
    rw [stamp_lit,neg v hv,Bool.false_and]

theorem tree_join {val : I → X → Bool} {xs lo hi : List X}
    {ys zs : List (Row I X)} (hy : TreeOK val lo ys) (hz : TreeOK val hi zs)
    (nl : lo.length ≤ hi.length) (size : lo.length + hi.length = xs.length)
    (sy : lo ⊆ xs) (sz : hi ⊆ xs) (i : I) (b : Bool)
    (pos : ∀ x ∈ lo, val i x=b) (neg : ∀ x ∈ hi, val i x≠b) :
    ∃ ts, TreeOK val xs ts := by
  let P := [(i,b)]
  refine ⟨ys.map (stamped P) ++ zs, ?_,?_,?_,?_⟩
  · rw [List.length_append,List.length_map,hy.len,hz.len,size]
  · intro t ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact sy (hy.src a ha)
    · exact sz (hz.src _ h)
  · apply join_rows hy.good hz.good
    · intro a ha
      simp [P,lit,pos _ (hy.src _ ha)]
    · intro a ha
      simpa [P,lit] using neg _ (hz.src _ ha)
  · rw [weight_plus,weight_stamp,hy.len]
    simp only [P,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one]
    rw [Nat.pow_add, Nat.pow_add]
    have mid := Nat.mul_le_mul (Nat.mul_le_mul_left (4^lo.length) hy.cost) hz.cost
    apply Nat.le_trans mid
    rw [← Nat.mul_pow,← size,Nat.add_comm lo.length hi.length]
    exact branch_arithmetic _ _ nl

#print axioms tree_join

theorem make_tree (val : I → X → Bool) (coords : List I) (xs : List X)
    (nd : xs.Nodup) (diff : ∀ x ∈ xs, ∀ y ∈ xs, (∀ i ∈ coords, val i x=val i y) → x=y) :
    ∃ ys, TreeOK val xs ys := by
  induction coords generalizing xs with
  | nil =>
    have h1 := at_most_one xs nd (fun x hx y hy => diff x hx y hy (by simp))
    cases xs with
    | nil => exact ⟨[],rfl,by simp,by simp [rowsOK],by simp [weight]⟩
    | cons x xs =>
      have eh : xs=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h1; omega)
      subst xs
      refine ⟨[(x,[])],rfl,?_,?_,?_⟩
      · simp
      · simp [rowsOK,lit]
      · simp [weight]
  | cons i coords ih =>
    let us := select xs (fun x => val i x=true)
    let vs := select xs (fun x => ¬ val i x=true)
    have hu : us ⊆ xs := fun _ h => (sel_mem.mp h).1
    have hv : vs ⊆ xs := fun _ h => (sel_mem.mp h).1
    have tu : ∀ z ∈ us, val i z=true := fun _ h => (sel_mem.mp h).2
    have fv : ∀ z ∈ vs, val i z=false := fun z h =>
      Bool.eq_false_iff.mpr (sel_mem.mp h).2
    have base : ∀ l : List X, l ⊆ xs → ∀ b : Bool, (∀ x ∈ l, val i x=b) →
        ∀ x ∈ l, ∀ y ∈ l, (∀ j ∈ coords, val j x=val j y) → x=y := by
      intro l sub b agree x hx y hy e
      apply diff x (sub hx) y (sub hy)
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · exact (agree x hx).trans (agree y hy).symm
      · exact e _ h
    obtain ⟨ys,hy⟩ := ih us (sel_nd nd _) (base us hu true tu)
    obtain ⟨zs,hz⟩ := ih vs (sel_nd nd _) (base vs hv false fv)
    have size : us.length+vs.length=xs.length := split_len xs _
    rcases Nat.le_total us.length vs.length with h|h
    · exact tree_join hy hz h size hu hv i true tu (fun _ hm => (sel_mem.mp hm).2)
    · exact tree_join hz hy h ((Nat.add_comm _ _).trans size) hv hu i false fv
        (fun x hx => by simp [tu x hx])

#print axioms make_tree

abbrev ClassRow (I X : Type) := List X × List (I × Bool)

structure BlockOK (val : I → X → Bool) (q e : Nat) (b : ClassRow I X) : Prop where
  nd : b.1.Nodup
  sep : ∀ x ∈ b.1, ∀ y ∈ b.1, (∀ i, val i x=val i y) → x=y
  width : b.2.length ≤ q
  size : b.1.length ≤ 2^e
  own : ∀ x ∈ b.1, lit val b.2 x=true

def blocksApart (val : I → X → Bool) (a b : ClassRow I X) :=
  ∀ y ∈ b.1, lit val a.2 y=false

def members (bs : List (ClassRow I X)) := bs.flatMap Prod.fst

theorem tree_cost_small {s m e : Nat} (h : 4^s ≤ m^m) (size : m ≤ 2^e) :
    2*s ≤ e*m := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_mul,Nat.pow_mul]
  exact Nat.le_trans h (Nat.pow_le_pow_left size m)

theorem blocks_tree (val : I → X → Bool) (coords : List I) (full : ∀ i, i ∈ coords)
    (q e : Nat) (blocks : List (ClassRow I X))
    (ok : ∀ b ∈ blocks, BlockOK val q e b)
    (apart : blocks.Pairwise (blocksApart val)) :
    ∃ ys : List (Row I X), ys.length = (members blocks).length ∧
      (∀ a ∈ ys, a.1 ∈ members blocks) ∧ rowsOK val ys ∧
      2*weight ys ≤ (2*q+e)*ys.length := by
  induction blocks with
  | nil => exact ⟨[],rfl,by simp,by simp [rowsOK],by simp [weight]⟩
  | cons b bs ih =>
    have hb := ok b List.mem_cons_self
    obtain ⟨cross,tail⟩ := List.pairwise_cons.mp apart
    obtain ⟨zs,zlen,zsrc,zok,zw⟩ := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) tail
    obtain ⟨ys,hy⟩ := make_tree val coords b.1 hb.nd
      (fun x hx y hy' eq => hb.sep x hx y hy' (fun i => eq i (full i)))
    have prod : members (b::bs) = b.1 ++ members bs := by simp only [members,List.flatMap_cons]
    refine ⟨ys.map (stamped b.2) ++ zs, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append,List.length_map,zlen,hy.len,prod,List.length_append]
    · intro a ha
      rw [prod]
      rcases List.mem_append.mp ha with h|h
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        exact List.mem_append.mpr (.inl (hy.src x hx))
      · exact List.mem_append.mpr (.inr (zsrc _ h))
    · apply join_rows hy.good zok
      · exact fun a ha => hb.own a.1 (hy.src a ha)
      · intro a ha
        obtain ⟨b',m,h⟩ := List.mem_flatMap.mp (zsrc a ha)
        exact cross b' m _ h
    · rw [weight_plus,weight_stamp, List.length_append,List.length_map,hy.len,
        Nat.mul_add (2*q+e),Nat.mul_add 2 (_ + _) (weight zs)]
      apply Nat.add_le_add _ zw
      have c1 := tree_cost_small hy.cost hb.size
      have c2 := Nat.mul_le_mul_right b.1.length hb.width
      rw [Nat.mul_comm b.1.length, Nat.add_mul,Nat.mul_assoc 2 q]
      omega

theorem cost_filter (ys : List (Row I X)) (k : Nat) :
    (k+1)*(ys.length-(select ys (fun z => z.2.length ≤ k)).length) ≤ weight ys := by
  induction ys with
  | nil => simp [weight]
  | cons a ys ih =>
    rw [weight,List.length_cons,sel_cons]
    split
    · rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
      omega
    · have ag : ys.length+1 - (select ys (fun z => z.2.length ≤ k)).length ≤
                (ys.length - (select ys (fun z => z.2.length ≤ k)).length)+1 := by omega
      have h := Nat.mul_le_mul_left (k+1) ag
      rw [Nat.mul_add,Nat.mul_one] at h
      omega

/- Finite form. A class is recognizable by q literals among all later
   classes and has at most 2^e members. Every k yields an absolute bound
   via the lower tail of the ordinary binomial coefficients. -/
theorem private_tail [DecidableEq I] (coords : List I)
    (nd : coords.Nodup) (full : ∀ i, i ∈ coords)
    (val : I → X → Bool) (q e k : Nat) (blocks : List (ClassRow I X))
    (ok : ∀ b ∈ blocks, BlockOK val q e b)
    (apart : blocks.Pairwise (blocksApart val)) :
    2*(k+1)*((members blocks).length-volume coords.length k) ≤
      (2*q+e)*(members blocks).length := by
  obtain ⟨ys,len,_,good,c⟩ := blocks_tree val coords full q e blocks ok apart
  let short := select ys (fun z => z.2.length ≤ k)
  have tri : Separates (fun i (a : Row I X) => val i a.1) k Prod.snd short := by
    refine ⟨?_,?_⟩
    · intro a ha
      obtain ⟨ma,hk⟩ := sel_mem.mp ha
      exact ⟨hk,good.1 a ma⟩
    · exact List.Pairwise.filter _ good.2
  have top : short.length ≤ volume coords.length k :=
    triangular_bound coords nd full short (fun i a => val i a.1) k Prod.snd tri
  rw [← len,Nat.mul_assoc]
  apply Nat.le_trans _ c
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ (cost_filter ys k)
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left top ys.length)

#print axioms private_tail

end
end Phase6B.Triangle
