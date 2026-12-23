import Band
import LocalCount
import Disperser

/- Convert visits of actual private trees to the counters used by Band. -/
namespace Phase6B.Visits
open Classical Phase6B.Band Phase6B.Stack Phase6B.Semantic Phase6B.LocalCount
noncomputable section
variable {A : Type}

abbrev TraceOf (A : Type) := Nat → List A

def Touch (P : TraceOf A) (a b : Nat) (x : A) := ∃ i, a ≤ i ∧ i ≤ b ∧ x ∈ P i

def Pass (E : A → A → Prop) (P : TraceOf A) :=
  ∀ a b x y, E x y → Touch P a b y → y ∉ P a → y ∉ P b → Touch P a b x

theorem card_mono (F G : Nat → Prop) (n : Nat)
    (le : ∀ i < n, F i → G i) : card F n ≤ card G n := by
  have h := subadd F G (fun _ => False) n (fun i hi f => .inl (le i hi f))
  have z := empty_count (fun _ => False) n (fun _ _ => id)
  omega

def hits (P : TraceOf A) (p : Nat → A) (w : Nat) : Count where
  seen a b := card (fun i => Touch P a b (p i)) w
  part a i b _ _ := by
    apply subadd
    intro j _ h
    obtain ⟨k,l,r,m⟩ := h
    by_cases e : k ≤ i
    · exact .inl ⟨k,l,e,m⟩
    exact .inr ⟨k,by omega,r,m⟩
  mono a i j b ai _ jb := by
    apply card_mono
    intro k _ h
    obtain ⟨n,l,r,m⟩ := h
    exact ⟨n,by omega,by omega,m⟩

structure Block (A : Type) where
  w : Nat
  cells : List A
  tag : A → A
  input : Nat → A
  output : Nat → A

def Owns (U : Block A) (p : Nat → A) :=
  Distinct p (256*U.w) ∧ ∀ j < 256*U.w, p j ∈ U.cells ∧ U.tag (p j)=p j

def occ (P : TraceOf A) (i : Nat) (U : Block A) :=
  select U.cells (fun v => v ∈ P i)

def excess (P : TraceOf A) (i : Nat) (U : Block A) :=
  (occ P i U).length - U.w/32

def fee (P : TraceOf A) (W : List (Block A)) : Cost := fun i => total (excess P i) W

theorem cost_add {X : Type} (f : X → Nat) (u v : List X) :
    total f (u++v) = total f u + total f v := by
  induction u with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.add_assoc]

theorem paid {X : Type} (f : X → Nat) {x : X} {xs : List X} (mem : x ∈ xs) :
    f x ≤ total f xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [total]
    rcases List.mem_cons.mp mem with rfl|h
    · omega
    have := ih h
    omega

theorem count_images {p : Nat → A} {w : Nat} (dist : Distinct p w) (l : List A) :
    card (fun i => p i ∈ l) w ≤ l.length := by
  induction l with
  | nil =>
    have h := empty_count (fun i => p i ∈ ([] : List A)) w (by simp)
    exact Nat.le_of_eq h
  | cons x xs ih =>
    have a := subadd (fun i => p i ∈ x::xs) (fun i => p i=x)
      (fun i => p i ∈ xs) w (fun _ _ => List.mem_cons.mp)
    have b := single_count (fun i => p i=x) w
      (fun i hi j hj e f => dist i hi j hj (e.trans f.symm))
    rw [List.length_cons]
    omega

def Busy (P : TraceOf A) (U : Block A) (p : Nat → A) (i j : Nat) :=
  p j ∈ (occ P i U).map U.tag

variable {P : TraceOf A} {p : Nat → A} {U : Block A} {W : List (Block A)}

theorem busy_bound (P : TraceOf A) (m : U ∈ W) (own : Owns U p) (i : Nat) :
    card (Busy P U p i) (256*U.w) ≤ fee P W i + U.w/32 := by
  have raw := count_images own.1 ((occ P i U).map U.tag)
  rw [List.length_map] at raw
  have part : (occ P i U).length - U.w/32 ≤ fee P W i := paid (excess P i) m
  unfold Busy
  omega

theorem one (P : TraceOf A) (m : U ∈ W) (own : Owns U p) (i : Nat) :
    (hits P p (256*U.w)).seen i i ≤ fee P W i + U.w/32 := by
  apply Nat.le_trans _ (busy_bound P m own i)
  apply card_mono
  intro j hj h
  obtain ⟨k,l,r,mem⟩ := h
  have eq : k=i := by omega
  subst k
  obtain ⟨c,e⟩ := own.2 j hj
  exact List.mem_map.mpr ⟨p j,sel_mem.mpr ⟨c,mem⟩,e⟩

#print axioms cost_add
#print axioms busy_bound
#print axioms one

def Free (P : TraceOf A) (U : Block A) (p : Nat → A) (a b j : Nat) :=
  Touch P a b (p j) ∧ ¬Busy P U p a j ∧ ¬Busy P U p b j

theorem available (P : TraceOf A) (m : U ∈ W) (own : Owns U p) (a b : Nat) :
    (hits P p (256*U.w)).seen a b ≤
      card (Free P U p a b) (256*U.w) + (fee P W a + U.w/32) + (fee P W b + U.w/32) := by
  have l := busy_bound P m own a
  have r := busy_bound P m own b
  have h := subadd (fun j => Touch P a b (p j))
    (fun j => Free P U p a b j ∨ Busy P U p a j) (Busy P U p b) (256*U.w)
    (fun j _ visit => by
      by_cases x : Busy P U p a j
      · exact .inl (.inr x)
      by_cases y : Busy P U p b j
      · exact .inr y
      exact .inl (.inl ⟨visit,x,y⟩))
  have g := subadd (fun j => Free P U p a b j ∨ Busy P U p a j)
    (Free P U p a b) (Busy P U p a) (256*U.w) (fun _ _ => id)
  change card (fun j => Touch P a b (p j)) (256*U.w) ≤ _
  omega

inductive Route (E : A → A → Prop) (U : Block A) (y : A) : A → Prop
  | self : Route E U y y
  | prev {x z} : Route E U y z → z ∈ U.cells → U.tag z=y → E x z → Route E U y x

variable {a b j h : Nat} {E : A → A → Prop}

theorem go (step : Pass E P) (free : Free P U p a b j) {x : A}
    (rt : Route E U (p j) x) : Touch P a b x := by
  induction rt with
  | self => exact free.1
  | @prev x z _ c eq arc ih =>
    apply step a b x z arc ih
    · intro mem
      exact free.2.1 (List.mem_map.mpr ⟨z,sel_mem.mpr ⟨c,mem⟩,eq⟩)
    · intro mem
      exact free.2.2 (List.mem_map.mpr ⟨z,sel_mem.mpr ⟨c,mem⟩,eq⟩)

def Link (E : A → A → Prop) (h : Nat) (src : Nat → A) (width : Nat)
    (U : Block A) (p : Nat → A) :=
  ∀ F G : Nat → Prop, 8*h ≤ card F width → 8*h ≤ card G (256*U.w) →
    ∃ i < width, ∃ j < 256*U.w, F i ∧ G j ∧ Route E U (p j) (src i)

theorem propagate (step : Pass E P) (m : U ∈ W) (own : Owns U p)
    {src : Nat → A} {width : Nat} (size : U.w ≤ 2*h) (link : Link E h src width U p)
    (lo : fee P W a ≤ 6*h) (hi : fee P W b ≤ 6*h)
    (many : 40*h ≤ (hits P p (256*U.w)).seen a b) :
    width - 8*h ≤ (hits P src width).seen a b := by
  have available' := available P m own a b
  have ok : 8*h ≤ card (Free P U p a b) (256*U.w) := by omega
  let T := fun i => Touch P a b (src i)
  have few : ¬8*h ≤ card (fun i => ¬T i) width := by
    intro bad
    obtain ⟨_,_,_,_,no,target,rt⟩ := link _ _ bad ok
    exact no (go step target rt)
  have all := complement T width
  change width - 8*h ≤ card T width
  omega

theorem extend_card {F : Nat → Prop} {w n : Nat} (le : w ≤ n) :
    card F w ≤ card (fun i => i < w ∧ F i) n := by
  have h : card F w = card (fun i => i < w ∧ F i) w :=
    Disperser.card_eq (fun i hi => ⟨fun f => ⟨hi,f⟩,And.right⟩)
  rw [h]
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [card]
    omega

theorem link_exists {src : Nat → A} {w : Nat}
    (hp : 0 < h) (ws : w ≤ 512*h) (wt : U.w ≤ 2*h) :
    ∃ M : Nat → Nat → Nat,
      (∀ j < 512*h, ∀ k < 64*130, M j k < 512*h) ∧
      ((∀ j < 256*U.w, ∀ k < 64*130, M j k < w → Route E U (p j) (src (M j k))) →
       Link E h src w U p) := by
  obtain ⟨M,range,conn⟩ := Disperser.disperser (r:=8*h) (by omega)
  have eq : 64*(8*h) = 512*h := by omega
  rw [eq] at range
  refine ⟨M,range,?_⟩
  intro routes F G mf mg
  obtain ⟨j,_,⟨hj,gj⟩,k,hk,hi,fi⟩ := conn (fun i => i<w ∧ F i)
    (fun j => j<256*U.w ∧ G j)
    (Nat.le_trans mf (extend_card (by omega))) (Nat.le_trans mg (extend_card (by omega)))
  exact ⟨_,hi,_,hj,fi,gj,routes j hj k hk hi⟩

#print axioms propagate
#print axioms link_exists

theorem universal_links (hp : 0 < h) :
    ∃ M : Nat → Nat → Nat, (∀ j < 512*h, ∀ k < 64*130, M j k < 512*h) ∧
      ∀ (A : Type) (E : A → A → Prop) (U : Block A) (src p : Nat → A) (w : Nat),
        w ≤ 512*h → U.w ≤ 2*h →
        (∀ j < 256*U.w, ∀ k < 64*130, M j k < w → Route E U (p j) (src (M j k))) →
        Link E h src w U p := by
  obtain ⟨M,range,conn⟩ := Disperser.disperser (r:=8*h) (by omega)
  have eq : 64*(8*h) = 512*h := by omega
  rw [eq] at range
  refine ⟨M,range,?_⟩
  intro A E U src p w ws wt routes F G mf mg
  obtain ⟨j,_,⟨hj,gj⟩,k,hk,hi,fi⟩ := conn (fun i => i<w ∧ F i)
    (fun j => j<256*U.w ∧ G j)
    (Nat.le_trans mf (extend_card (by omega))) (Nat.le_trans mg (extend_card (by omega)))
  exact ⟨_,hi,_,hj,fi,gj,routes j hj k hk hi⟩

#print axioms universal_links

end
end Phase6B.Visits
