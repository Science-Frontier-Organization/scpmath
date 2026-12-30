import FirstBatch.I.Combinatorics

namespace FirstBatch.I.Freeze
open Phase6B Phase6B.Semantic Phase6B.Mix Phase6B.Eight Phase6B.Segments
open Phase6B.Windows Phase6B.Seeds Phase6B.Triangle Phase6B.Frequency Phase6B.Volume
open Phase6B.Boolean Phase6B.Explicit Phase7B
noncomputable section

/-! Corollary 17, original proof. Freeze exactly the positions in s.
Unused coordinates on the two sides of a grid are zeroed. Frozen
positions go to the left side of the extended grid. -/

variable {ι Q : Type} [DecidableEq ι] {s : Finset ι} {r : ℕ}
abbrev Left (s : Finset ι) := {i : ι // i ∉ s}

def embed (v : Word s) (x : Word (Left s)) : Word ι :=
  fun i => if hi : i ∈ s then v ⟨i,hi⟩ else x ⟨i,hi⟩

def front (s : Finset ι) (x : Word ι) : Word s := fun i => x i.val
def back (s : Finset ι) (x : Word ι) : Word (Left s) := fun i => x i.val

theorem rebuild (x : Word ι) (s : Finset ι) : embed (front s x) (back s x) = x := by
  funext i
  unfold embed front back
  split <;> rfl

theorem inject (v : Word s) : Function.Injective (embed v) := by
  intro x y h
  funext i
  simpa [embed,i.property] using congrFun h i.val

theorem sensitive {F : Word ι → Prop} (se : Sensitive F) (v : Word s) :
    Sensitive (F ∘ embed v) := by
  intro z y hz hy j he
  have h := se _ _ hz hy j.val (by
    intro i hi
    unfold embed
    split
    · rfl
    · exact he _ (fun e => hi (congrArg Subtype.val e)))
  simpa [embed,j.property] using h

theorem grid {F : Word ι → Prop} (rf : RectFree F r) (v : Word s) :
    RectFree (F ∘ embed v) r := by
  intro u ys zs ny nz py pz all
  let one : Word s := fun _ => true
  let zero : Word s := fun _ => false
  let a := embed one u
  have m : Projected a (ys.map (embed v)) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    funext i
    by_cases hi : i ∈ s
    · simp [a,one,Mix.bits,embed,hi]
    · simpa [a,Mix.bits,embed,hi] using congrFun (py y hy) ⟨i,hi⟩
  have n : Projected (inv a) (zs.map (embed zero)) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    funext i
    by_cases hi : i ∈ s
    · simp [a,one,zero,Mix.bits,inv,embed,hi]
    · simpa [a,Mix.bits,inv,embed,hi] using congrFun (pz z hz) ⟨i,hi⟩
  have h := rf a _ _ (ny.map (inject v)) (nz.map (inject zero)) m n (by
    intro y hy z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    have e : patch a (embed v x) (embed zero w) = embed v (patch u x w) := by
      funext i
      by_cases hi : i ∈ s <;> simp [a,one,patch,embed,hi]
    rw [e]
    exact all x hx w hw)
  simpa only [List.length_map] using h

def graph (G : Graph ι Q) (v : Word s) : Graph (Left s) Q where
  start := G.start
  finish := G.finish
  free p q := G.free p q ∨ ∃ i : s, G.edge p i.val (v i) q
  edge p i b q := G.edge p i.val b q

variable {G : Graph ι Q} {x : Word ι} {v : Word s} {p q : Q}

theorem lift_walk {y a : Word (Left s)} (h : Walk (graph G v) y p a q) :
    ∃ b, Walk G (embed v y) p b q := by
  induction h with
  | stop p => exact ⟨_,.stop p⟩
  | free g _ ih =>
    obtain ⟨_,w⟩ := ih
    rcases g with m | ⟨i,e⟩
    · exact ⟨_,.free m w⟩
    · exact ⟨_,.test (i:=i.val) (by simpa [embed,i.property] using e) w⟩
  | @test _ _ _ _ i g _ ih =>
    obtain ⟨_,w⟩ := ih
    exact ⟨_,.test (i:=i.val) (by simpa [graph,embed,i.property] using g) w⟩

theorem sound {F : Word ι → Prop} (rel : Reliable G F) (v : Word s) :
    Reliable (graph G v) (F ∘ embed v) := by
  intro y a h
  obtain ⟨b,w⟩ := lift_walk h
  exact rel _ b w

theorem delete_frozen {t : List ι} (h : Reads G x p t q)
    (inc : ∀ i ∈ repeated t, i ∈ s) :
    ∃ z, Reads (graph G (front s x)) (back s x) p z q ∧ z.Nodup ∧
      ∀ i ∈ z, i.val ∈ t := by
  induction h with
  | stop => exact ⟨[],.stop _,by simp⟩
  | free g _ ih =>
    obtain ⟨z,a,b,c⟩ := ih inc
    exact ⟨z,.free (.inl g) a,b,c⟩
  | @test _ _ _ t i g _ ih =>
    obtain ⟨z,a,b,c⟩ := ih (fun j hj => inc j ((mem_rep ..).mpr (.inl hj)))
    by_cases hi : i ∈ s
    · exact ⟨z,.free (.inr ⟨⟨i,hi⟩,g⟩) a,b,fun j hj => .tail _ (c j hj)⟩
    · refine ⟨⟨i,hi⟩::z,.test g a,List.nodup_cons.mpr ⟨?_,b⟩,?_⟩
      · intro hz
        exact hi (inc i ((mem_rep ..).mpr (.inr ⟨rfl,c _ hz⟩)))
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hh
        · exact .head _
        · exact .tail _ (c j hh)

#print axioms grid
#print axioms sound
#print axioms delete_frozen
end
end FirstBatch.I.Freeze
