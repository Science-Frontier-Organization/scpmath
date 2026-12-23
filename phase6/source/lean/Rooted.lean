import Bridge

/- A graph with distinct children, exactly its valid vertices, and a single root. -/
namespace Phase6B.Rooted
open Classical Phase6B.Bridge Phase6B.Binary Phase6B.Guard Phase6B.Family
     Phase6B.Semantic Phase6B.Honest
noncomputable section

variable {V : Type} (P : V → List V) (z : V)

def Rooted := ∀ d : Gate V → Prop, d (output P z) →
    (∀ x y, d x → y ∈ kids P x → d y) → ∀ x, Valid P x → d x

theorem no_duplicates (x : Gate V) : (kids P x).Nodup := by
  cases x with
  | test v s i => cases i <;> simp [kids,output]
  | data v s => simp [kids]
  | total v i => cases i <;> simp [kids]

theorem backward {p : Nat → Prop} {i n : Nat} (le : i ≤ n)
    (down : ∀ j, p (j+1) → p j) : p n → p i := by
  induction le with
  | refl => exact id
  | step _ ih => exact fun h => ih (down _ h)

theorem at_index {A : Type} {L : List A} {x : A} (d : A) (mem : x ∈ L) :
    ∃ i, i < L.length ∧ L.getD i d = x := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  exact ⟨i,hi,by simp [List.getD,List.getElem?_eq_getElem hi,eq]⟩

theorem all_connected (anc : Phase6B.Thrifty.Ancestors (predecessors P) z) :
    Rooted P z := by
  intro d full closed
  have tot (v : V) (has : d (output P v)) (i : Nat)
      (idx : i ≤ (patterns (P v)).length) : d (.total v i) :=
    backward (p:=fun j => d (.total v j)) idx
      (fun j h => closed (.total v (j+1)) _ h List.mem_cons_self) has
  have data (v : V) (has : d (output P v)) (s : List V)
      (mem : s ∈ patterns (P v)) : d (.data v s) := by
    obtain ⟨i,hi,eq⟩ := at_index [] mem
    apply closed _ _ (tot v has (i+1) hi)
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (by rw [eq]))
  have tst (v : V) (has : d (output P v)) (s : List V)
      (mem : s ∈ patterns (P v)) (i : Nat) (idx : i ≤ (P v).length) :
      d (.test v s i) :=
    backward (p:=fun j => d (.test v s j)) idx
      (fun j h => closed (.test v s (j+1)) _ h List.mem_cons_self)
      (closed _ _ (data v has s mem) List.mem_cons_self)
  have seen : ∀ v, d (output P v) := by
    apply anc (fun v => d (output P v)) full
    intro v y hv hy
    obtain ⟨i,hi,eq⟩ := at_index v (show y ∈ P v from hy)
    apply closed _ _ (tst v hv [] (empty_pattern _) (i+1) hi)
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (by rw [eq]))
  intro x ok
  cases x with
  | test v s i => exact tst _ (seen v) _ ok.1 i ok.2
  | data v s => exact data _ (seen v) s ok
  | total v i => exact tot _ (seen v) i ok

#print axioms no_duplicates
#print axioms all_connected

theorem trim (v : V) {L : List (Gate V)} (has : ∀ x, Valid P x → x ∈ L) :
    ∃ U : List (Gate V), U.length ≤ L.length ∧ U.Nodup ∧
      (∀ x, x ∈ U ↔ Valid P x) ∧ 2 ≤ U.length := by
  let U := distinct (select L (Valid P))
  have mem : ∀ x, x ∈ U ↔ Valid P x := by
    intro x
    unfold U
    rw [distinct_mem,sel_mem]
    exact ⟨And.right,fun h => ⟨has x h,h⟩⟩
  have nd : U.Nodup := distinct_nd _
  refine ⟨U,list_bound nd (fun x m => has x ((mem x).mp m)),nd,mem,?_⟩
  have pair : [Gate.test v [] 0,Gate.total v 0] ⊆ U := by
    intro x h
    apply (mem x).mpr
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨empty_pattern _,Nat.zero_le _⟩
    rw [List.mem_singleton.mp h]
    exact Nat.zero_le _
  exact list_bound (by simp) pair

theorem finite_max {W : Type} (L : List W) (f : W → Nat) :
    ∃ b, ∀ x ∈ L, f x < b := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons y ys ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b+f y+1,?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl|m
    · omega
    have := h _ m
    omega

theorem levels {L : List (Gate V)} (codes : ∀ x, x ∈ L ↔ Valid P x)
    (r : V → Nat) (order : ∀ x, ∀ y ∈ P x, r y < r x) :
    ∃ a : Gate V → Nat, ∀ x ∈ L, ∀ y ∈ kids P x, y ∈ L ∧ a y < a x := by
  obtain ⟨b,lt⟩ := finite_max L (stage P)
  refine ⟨fun x => r (owner x) * b + stage P x,?_⟩
  intro x hx y hy
  obtain ⟨vy,step⟩ := earlier P r order ((codes x).mp hx) hy
  have mem := (codes y).mpr vy
  refine ⟨mem,?_⟩
  change r (owner y)*b + stage P y < r (owner x)*b + stage P x
  rcases step with h|⟨e,h⟩
  · have hm := Nat.mul_le_mul_right b (show r (owner y)+1 ≤ r (owner x) from h)
    rw [Nat.succ_mul] at hm
    have sy := lt y mem
    omega
  · rw [e]
    exact Nat.add_lt_add_left h _

#print axioms trim
#print axioms levels

end
end Phase6B.Rooted
