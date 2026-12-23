import Margin

/- Count small and large classes separately, using Triangle.private_tail.
   All counts concern the original rows, even when several filters are applied. -/
namespace Phase6B.Frequency
open Classical Phase6B.Semantic Phase6B.Triangle Phase6B.Wring Phase6B.Margin
noncomputable section

variable {X Y Z I : Type}

abbrev Word (I : Type) := I → Bool

def images (xs : List X) (f : X → Y) := distinct (xs.map f)

theorem images_mem {xs : List X} {f : X → Y} {y : Y} :
    y ∈ images xs f ↔ ∃ x ∈ xs, f x = y := by
  unfold images
  rw [distinct_mem,List.mem_map]

theorem images_nd (xs : List X) (f : X → Y) : (images xs f).Nodup :=
  distinct_nd _

theorem occurrence {xs : List X} (x : X) (hx : x ∈ xs) (f : X → Y) :
    f x ∈ images xs f := images_mem.mpr ⟨x,hx,rfl⟩

def prod (ys : List Y) (zs : List Z) :=
  ys.flatMap fun y => zs.map (fun z => (y,z))

theorem prod_len (ys : List Y) (zs : List Z) : (prod ys zs).length=ys.length*zs.length :=
  block_len ys _ zs.length (fun _ _ => List.length_map _)

theorem prod_mem {ys : List Y} {zs : List Z} {y : Y} {z : Z}
    (a : y ∈ ys) (b : z ∈ zs) : (y,z) ∈ prod ys zs :=
  List.mem_flatMap.mpr ⟨y,a,List.mem_map.mpr ⟨z,b,rfl⟩⟩

theorem count_by_tags (xs : List X) (nd : xs.Nodup) (ts : List Y)
    (p : Y → X → Prop) (cov : ∀ x ∈ xs, ∃ t ∈ ts, p t x)
    (un : ∀ t ∈ ts, ∀ x ∈ xs, ∀ y ∈ xs, p t x → p t y → x=y) :
    xs.length ≤ ts.length := by
  have h := cover_len xs ts p 1 cov (by
    intro t ht
    apply at_most_one _ (sel_nd nd _)
    intro x hx y hy
    obtain ⟨mx,px⟩ := sel_mem.mp hx
    obtain ⟨my,py⟩ := sel_mem.mp hy
    exact un t ht x mx y my px py)
  simpa using h

theorem cube_size (coords : List I) (full : ∀ i, i ∈ coords)
    (xs : List (Word I)) (nd : xs.Nodup) : xs.length ≤ 2^coords.length := by
  rw [← vectors_len]
  apply count_by_tags xs nd _ (fun t x => coords.map x=t)
  · intro x _
    exact ⟨_,vectors_mem.mpr (List.length_map x),rfl⟩
  · intro _ _ x _ y _ e f
    exact funext (fun i => List.map_inj_left.mp (e.trans f.symm) _ (full i))

def bucket (xs : List X) (f : X → Y) (y : Y) :=
  select xs (fun x => f x=y)

theorem bucket_mem {xs : List X} {f : X → Y} {y : Y} {x : X} :
    x ∈ bucket xs f y ↔ x ∈ xs ∧ f x=y := sel_mem

def Big (xs : List X) (f : X → Y) (e : Nat) (x : X) :=
  2^e < (bucket xs f (f x)).length

def largeIDs (xs : List X) (f : X → Y) (e : Nat) :=
  select (images xs f) (fun y => 2^e < (bucket xs f y).length)

theorem large_covers {xs : List X} {f : X → Y} {e : Nat}
    {x : X} (mx : x ∈ xs) (h : Big xs f e x) : f x ∈ largeIDs xs f e :=
  sel_mem.mpr ⟨occurrence _ mx _,h⟩

theorem lower_flat (xs : List X) (f : X → List Y) (k : Nat)
    (h : ∀ x ∈ xs, k ≤ (f x).length) : xs.length*k ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm,List.flatMap_cons,
        List.length_append]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem large_count (xs : List X) (nd : xs.Nodup) (f : X → Y) (e : Nat) :
    (largeIDs xs f e).length * 2^e ≤ xs.length := by
  let ids := largeIDs xs f e
  have nodup : ids.Nodup := sel_nd (images_nd _ _) _
  have h0 : ∀ t ∈ ids, 2^e ≤ (bucket xs f t).length :=
    fun _ h => Nat.le_of_lt (sel_mem.mp h).2
  apply Nat.le_trans (lower_flat ids _ _ h0)
  apply list_bound
  · apply block_nd _ _ nodup (fun _ _ => sel_nd nd _)
    intro i _ j _ x hx hy
    exact (bucket_mem.mp hx).2.symm.trans (bucket_mem.mp hy).2
  · intro x hx
    obtain ⟨_,_,m⟩ := List.mem_flatMap.mp hx
    exact (bucket_mem.mp m).1

def Private (xs : List (Word I)) (f : Word I → Y) (q : Nat) :=
  ∃ witness : Y → List (I × Bool), ∀ y ∈ images xs f, (witness y).length ≤ q ∧
    ∀ x ∈ xs, lit (fun i z => z i) (witness y) x = true ↔ f x=y

def TailOK (n q e k r : Nat) :=
  2*(k+1)*volume n k + (2*q+e)*r < 2*(k+1)*r

theorem arith_tail {n q e k r w : Nat} (room : TailOK n q e k r)
    (h : 2*(k+1)*(w-volume n k) ≤ (2*q+e)*w) : w < r := by
  unfold TailOK at room
  have sl : 2*q+e ≤ 2*(k+1) := by
    apply Nat.le_of_not_gt
    intro ht
    have aux := Nat.mul_le_mul_right r (Nat.le_of_lt ht)
    omega
  apply Nat.lt_of_not_ge
  intro high
  have g := Nat.mul_le_mul_right (w-r) sl
  rw [Nat.mul_sub,Nat.mul_sub] at g
  rw [Nat.mul_sub] at h
  have ge := Nat.mul_le_mul_left (2*q+e) high
  have ge2 := Nat.mul_le_mul_left (2*(k+1)) high
  have e1 := Nat.sub_le_iff_le_add.mp h
  have e2 := Nat.sub_le_iff_le_add.mp g
  omega

theorem small_count [DecidableEq I] (coords : List I)
    (nd : coords.Nodup) (full : ∀ i, i ∈ coords)
    (xs : List (Word I)) (nx : xs.Nodup) (f : Word I → Y) (q e k r : Nat)
    (hc : Private xs f q) (room : TailOK coords.length q e k r) :
    cnt xs (fun x => ¬Big xs f e x) < r := by
  obtain ⟨t,h⟩ := hc
  let ids := select (images xs f) (fun y => (bucket xs f y).length ≤ 2^e)
  let one := fun y => (bucket xs f y, t y)
  let bs := ids.map one
  let val := fun i (x : Word I) => x i
  have ok : ∀ b ∈ bs, BlockOK val q e b := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    obtain ⟨my,small⟩ := sel_mem.mp hy
    have z := h y my
    refine ⟨sel_nd nx _,?_,z.1,small,?_⟩
    · exact fun x _ a _ eq => funext eq
    · intro x hx
      obtain ⟨m,eq⟩ := bucket_mem.mp hx
      exact (z.2 x m).mpr eq
  have cross : bs.Pairwise (blocksApart val) := by
    have ni : ids.Nodup := sel_nd (images_nd _ _) _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ni
    intro y z hy _ ne x hx
    obtain ⟨mx,ex⟩ := bucket_mem.mp hx
    apply Bool.eq_false_iff.mpr
    intro hit
    have eq := (h _ (sel_mem.mp hy).1).2 x mx |>.mp hit
    exact ne (eq.symm.trans ex)
  have bound := arith_tail room (private_tail coords nd full val q e k bs ok cross)
  apply Nat.lt_of_le_of_lt _ bound
  apply list_bound (sel_nd nx _)
  intro x hx
  obtain ⟨mx,ne⟩ := sel_mem.mp hx
  have tag : f x ∈ ids := sel_mem.mpr ⟨occurrence x mx f,Nat.le_of_not_gt ne⟩
  exact List.mem_flatMap.mpr ⟨one (f x),List.mem_map.mpr ⟨_,tag,rfl⟩,bucket_mem.mpr ⟨mx,rfl⟩⟩

#print axioms large_count
#print axioms small_count

end
end Phase6B.Frequency
