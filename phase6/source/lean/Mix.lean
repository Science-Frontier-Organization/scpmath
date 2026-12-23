import Frequency

namespace Phase6B.Mix
open Classical Phase6B.Semantic Phase6B.Triangle Phase6B.Margin Phase6B.Frequency
noncomputable section

variable {I : Type}
abbrev Support (I : Type) := Word I → Word I

def inv (u : Word I) : Word I := fun i => !u i
def bits (u x : Word I) : Word I := fun i => u i && x i
def patch (u x y : Word I) : Word I := fun i => if u i then x i else y i
def tag (A : Support I) (x : Word I) := (A x,bits (A x) x)
def supp (ls : List I) (u : Word I) := select ls (fun i => u i=true)

def Sensitive (F : Word I → Prop) :=
  ∀ z y, F z → F y → ∀ j : I, (∀ i, i≠j → z i=y i) → z j=y j

/- A pair of words can provide complementary collections of segments.
   The hypotheses permit a coordinate to be entirely untested.
   Sensitivity rules out that possibility for any compatible splice. -/
def Mixes (F : Word I → Prop) (xs : List (Word I)) (A : Support I) :=
  ∀ x ∈ xs, ∀ y ∈ xs, ∀ z : Word I,
   (∀ i, A x i=true → z i=x i) → (∀ i, A y i=false → z i=y i) → F z

theorem miss_impossible {F : Word I → Prop} {xs : List (Word I)} {A : Support I}
    (se : Sensitive F) (mix : Mixes F xs A)
    {x y : Word I} (mx : x ∈ xs) (my : y ∈ xs)
    (agree : ∀ i, A x i=true → x i=y i) : ∀ j, A y j=true → A x j=true := by
  intro j hy
  cases h : A x j with
  | true => rfl
  | false =>
    let z := fun i => if i=j then !y i else y i
    have fy := mix y my y my y (fun _ _ => rfl) (fun _ _ => rfl)
    have fz : F z := by
      apply mix x mx y my
      · intro i hi
        have ne : i≠j := fun e => by subst i; simp [h] at hi
        simpa only [z,if_neg ne] using (agree _ hi).symm
      · intro i hi
        have ne : i≠j := fun e => by subst i; simp [hy] at hi
        simp [z,ne]
    have eq := se z y fz fy j (fun i ne => by simp [z,ne])
    simp [z] at eq

theorem tag_unique {F : Word I → Prop} {xs : List (Word I)} {A : Support I}
    (se : Sensitive F) (mix : Mixes F xs A)
    {x y : Word I} (mx : x ∈ xs) (my : y ∈ xs)
    (agree : ∀ i, A x i=true → x i=y i) : tag A x=tag A y := by
  have h := miss_impossible se mix mx my agree
  have g := miss_impossible se mix my mx (fun i e => (agree i (h i e)).symm)
  have eq : A x=A y := funext fun i => Bool.eq_iff_iff.mpr ⟨g i,h i⟩
  unfold tag
  rw [← eq]
  congr 1
  funext i
  cases e : A x i with
  | false => simp [bits,e]
  | true => simp [bits,e,agree _ e]

theorem private_tag (ls : List I) (full : ∀ i, i ∈ ls)
    {F : Word I → Prop} {xs : List (Word I)} {A : Support I}
    (se : Sensitive F) (mix : Mixes F xs A) (q : Nat)
    (sz : ∀ x ∈ xs, (supp ls (A x)).length ≤ q) :
    Private xs (tag A) q := by
  let t := fun a : Word I × Word I => (supp ls a.1).map (fun i => (i,a.2 i))
  refine ⟨t,?_⟩
  intro a ha
  obtain ⟨z,hz,rfl⟩ := images_mem.mp ha
  constructor
  · simp only [t, tag, List.length_map]; exact sz z hz
  intro x hx
  constructor
  · intro h
    apply Eq.symm
    apply tag_unique se mix hz hx
    intro i hi
    have hm : i ∈ supp ls (A z) := sel_mem.mpr ⟨full i,hi⟩
    have h0 : (i,bits (A z) z i) ∈ t (tag A z) := List.mem_map.mpr ⟨i,hm,rfl⟩
    have e := List.all_eq_true.mp h _ h0
    change (x i == bits (A z) z i)=true at e
    simpa [bits,hi] using (eq_of_beq e).symm
  · intro h
    rw [← h]
    apply List.all_eq_true.mpr
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    have b : A x i=true := (sel_mem.mp hi).2
    change (x i == bits (A x) x i)=true
    simp [bits,b]

def Projected (u : Word I) (xs : List (Word I)) :=
  ∀ x ∈ xs, bits u x=x

def RectFree (F : Word I → Prop) (r : Nat) :=
  ∀ (u : Word I) (ys zs : List (Word I)), ys.Nodup → zs.Nodup →
    Projected u ys → Projected (inv u) zs →
    (∀ y ∈ ys, ∀ z ∈ zs, F (patch u y z)) →
    ys.length<r ∨ zs.length<r

def values (xs : List (Word I)) (A : Support I) (u : Word I) :=
  images (bucket xs A u) (bits u)

theorem values_mem {xs : List (Word I)} {A : Support I} {u x : Word I}
    (mx : x ∈ xs) (h : A x=u) : bits u x ∈ values xs A u :=
  occurrence _ (bucket_mem.mpr ⟨mx,h⟩) _

theorem projection (u x : Word I) : bits u (bits u x)=bits u x := by
  funext i
  cases h : u i <;> simp [bits,h]

theorem complement_inj (xs : List (Word I)) (nd : xs.Nodup) (A : Support I) (x : Word I) :
    (bucket xs (tag A) (tag A x)).length ≤
      (images (bucket xs A (A x)) (bits (inv (A x)))).length := by
  let u := A x
  apply count_by_tags _ (sel_nd nd _) _ (fun z y => bits (inv u) y=z)
  · intro y hy
    obtain ⟨m,e⟩ := bucket_mem.mp hy
    have he : A y=u := congrArg Prod.fst e
    exact ⟨_,occurrence y (bucket_mem.mpr ⟨m,he⟩) _,rfl⟩
  · intro z _ y hy w hw ey ew
    have e1 : bits u y=bits u w := by
      have e2 := (bucket_mem.mp hy).2
      have e3 := (bucket_mem.mp hw).2
      have sy : A y=u := congrArg Prod.fst e2
      have sw : A w=u := congrArg Prod.fst e3
      have val : bits (A y) y=bits (A w) w := congrArg Prod.snd (e2.trans e3.symm)
      rwa [sy,sw] at val
    have e0 := ey.trans ew.symm
    funext i
    cases h : u i with
    | false => simpa [bits,inv,h] using congrFun e0 i
    | true => simpa [bits,h] using congrFun e1 i

theorem small_values {F : Word I → Prop} {xs : List (Word I)} {A : Support I}
    (nd : xs.Nodup) (mix : Mixes F xs A) {r e : Nat} (rf : RectFree F r)
    (sz : r≤2^e) {x : Word I} (big : Big xs (tag A) e x) :
    (values xs A (A x)).length < r := by
  let u := A x
  let us := bucket xs A u
  let ys := images us (bits u)
  let zs := images us (bits (inv u))
  have many : r ≤ zs.length :=
    Nat.le_trans sz (Nat.le_trans (Nat.le_of_lt big) (complement_inj xs nd A x))
  apply Or.resolve_right
    (rf u ys zs (images_nd _ _) (images_nd _ _) ?_ ?_ ?_) (Nat.not_lt_of_le many)
  · intro y hy
    obtain ⟨z,_,rfl⟩ := images_mem.mp hy
    exact projection _ _
  · intro y hy
    obtain ⟨z,_,rfl⟩ := images_mem.mp hy
    exact projection _ _
  · intro y hy z hz
    obtain ⟨a,ha,rfl⟩ := images_mem.mp hy
    obtain ⟨b,hb,rfl⟩ := images_mem.mp hz
    obtain ⟨ma,ea⟩ := bucket_mem.mp ha
    obtain ⟨mb,eb⟩ := bucket_mem.mp hb
    apply mix a ma b mb
    · intro i hi
      rw [ea] at hi
      simp [patch,bits,hi]
    · intro i hi
      rw [eb] at hi
      simp [patch,bits,inv,hi]

#print axioms tag_unique
#print axioms private_tag
#print axioms small_values

def diffMask (u v : Word I) : Word I := fun i => u i && !v i
def shortened (u : Word I) (K : List I) : Word I :=
    fun i => if i ∈ K then false else u i

def Trim (ls : List I) (xs : List (Word I)) (P A : Support I) (g : Nat) :=
  ∀ x ∈ xs, (∀ i, A x i=true → P x i=true) ∧
    (supp ls (diffMask (P x) (A x))).length ≤ g

theorem shrink_tag [DecidableEq I] {ls : List I} (nd : ls.Nodup)
    (full : ∀ i, i ∈ ls) {xs : List (Word I)} {P A : Support I} {g : Nat}
    (tr : Trim ls xs P A g) {x : Word I} (mx : x ∈ xs) :
    ∃ K ∈ budgetMasks ls g, A x=shortened (P x) K := by
  obtain ⟨sub,size⟩ := tr x mx
  obtain ⟨K,mk,eq⟩ := masks_complete ls nd _ (fun _ h => (sel_mem.mp h).1) size
  refine ⟨K,mk,?_⟩
  funext i
  have sk : i ∈ K ↔ diffMask (P x) (A x) i=true := by
    rw [← eq]
    simp [supp,sel_mem,full i]
  unfold shortened
  by_cases h : A x i=true
  · have hp := sub i h
    simp [sk,diffMask,h,hp]
  · have hg := Bool.eq_false_iff.mpr h
    cases he : P x i <;> simp [sk,diffMask,hg,he]

theorem budget_short {ls : List I} (nd : ls.Nodup) {K : List I} {g}
    (mk : K ∈ budgetMasks ls g) : K.length ≤ g := by
  obtain ⟨k,hk,p⟩ := List.mem_flatMap.mp mk
  rw [(picks_good nd p).2.1]
  exact Nat.le_of_lt_succ (List.mem_range.mp hk)

theorem bits_recover {u x y : Word I} {K : List I}
    (ha : bits (shortened u K) x=bits (shortened u K) y)
    (hk : K.map x=K.map y) : bits u x=bits u y := by
  funext i
  by_cases m : i ∈ K
  · have h := List.map_inj_left.mp hk i m
    simp [bits,h]
  · simpa [shortened,bits,m] using congrFun ha i

theorem half_images [DecidableEq I] {ls : List I} (nd : ls.Nodup)
    (full : ∀ i, i ∈ ls) {xs : List (Word I)} (nx : xs.Nodup)
    {F : Word I → Prop} {P A : Support I} {g r e}
    (tr : Trim ls xs P A g) (mix : Mixes F xs A) (rf : RectFree F r)
    (sz : r≤2^e) (u : Word I) (ys : List (Word I)) (sub : ys ⊆ xs)
    (hh : ∀ y ∈ ys, P y=u) (hg : ∀ y ∈ ys, Big xs (tag A) e y) :
    (images ys (bits u)).length ≤ volume ls.length g * (r * 2^g) := by
  let seen := images ys (bits u)
  let owns := fun K z => ∃ x ∈ ys, bits u x=z ∧ A x=shortened u K
  rw [← budget_len]
  apply cover_len seen (budgetMasks ls g) owns (r*2^g)
  · intro z hz
    obtain ⟨x,mx,ex⟩ := images_mem.mp hz
    obtain ⟨K,hk,eq⟩ := shrink_tag nd full tr (sub mx)
    rw [hh x mx] at eq
    exact ⟨K,hk,x,mx,ex,eq⟩
  · intro K hk
    have kl := budget_short nd hk
    by_cases any : ∃ z ∈ seen, owns K z
    · obtain ⟨_,_,w,mw,_,ew⟩ := any
      have sv := small_values nx mix rf sz (hg _ mw)
      rw [ew] at sv
      let a := shortened u K
      let T := prod (values xs A a) (vectors K.length)
      have len : T.length ≤ r*2^g := by
        unfold T
        rw [prod_len,vectors_len]
        exact Nat.mul_le_mul (Nat.le_of_lt sv) (Nat.pow_le_pow_right (by decide) kl)
      apply Nat.le_trans _ len
      let hits := fun (t : Word I × List Bool) z =>
        ∃ x : Word I, bits u x=z ∧ bits a x=t.1 ∧ K.map x=t.2
      apply count_by_tags _ (sel_nd (images_nd _ _) _) T hits
      · intro z hz
        obtain ⟨x,mx,ex,ax⟩ := (sel_mem.mp hz).2
        exact ⟨(bits a x,K.map x),prod_mem (values_mem (sub mx) ax)
            (vectors_mem.mpr (List.length_map x)),x,ex,rfl,rfl⟩
      · intro _ _ y _ z _ hy hz
        obtain ⟨x,h1,h2,h3⟩ := hy
        obtain ⟨v,g1,g2,g3⟩ := hz
        exact h1.symm.trans ((bits_recover (h2.trans g2.symm) (h3.trans g3.symm)).trans g1)
    · have emp : select seen (owns K)=[] :=
        List.eq_nil_iff_forall_not_mem.mpr (fun z hz => any ⟨z,sel_mem.mp hz⟩)
      rw [emp]
      exact Nat.zero_le _

def dual (P : Support I) : Support I := fun x => inv (P x)

theorem halves_cap [DecidableEq I] {ls : List I} (nd : ls.Nodup)
    (full : ∀ i, i ∈ ls) {xs : List (Word I)} (nx : xs.Nodup)
    {F : Word I → Prop} {P A B : Support I} {g r e}
    (ta : Trim ls xs P A g) (tb : Trim ls xs (dual P) B g)
    (ma : Mixes F xs A) (mb : Mixes F xs B) (rf : RectFree F r)
    (sz : r≤2^e) {ys : List (Word I)} (sub : ys.Sublist xs)
    (ga : ∀ y ∈ ys, Big xs (tag A) e y) (gb : ∀ y ∈ ys, Big xs (tag B) e y) :
    Cap ys P ((volume ls.length g * (r * 2^g))^2) := by
  intro u
  let vs := bucket ys P u
  have vsinc : vs.Sublist ys := List.filter_sublist
  have sb := vsinc.trans sub
  have ha : ∀ x ∈ vs, P x=u := fun _ hm => (bucket_mem.mp hm).2
  have hb : ∀ x ∈ vs, dual P x=inv u := fun x hm => congrArg inv (ha x hm)
  have left := half_images nd full nx ta ma rf sz u vs sb.subset ha
     (fun x hx => ga x (vsinc.subset hx))
  have right := half_images nd full nx tb mb rf sz (inv u) vs sb.subset hb
     (fun x hx => gb x (vsinc.subset hx))
  rw [Nat.pow_two]
  apply Nat.le_trans _ (Nat.mul_le_mul left right)
  rw [← prod_len]
  apply count_by_tags vs (sb.nodup nx) _ (fun t x => bits u x=t.1 ∧ bits (inv u) x=t.2)
  · intro x hx
    exact ⟨(bits u x,bits (inv u) x),prod_mem (occurrence x hx _) (occurrence x hx _),rfl,rfl⟩
  · intro _ _ x _ y _ hx hy
    funext i
    cases h : u i with
    | false => simpa [bits,inv,h] using congrFun (hx.2.trans hy.2.symm) i
    | true => simpa [bits,h] using congrFun (hx.1.trans hy.1.symm) i

#print axioms half_images
#print axioms halves_cap

end
end Phase6B.Mix
