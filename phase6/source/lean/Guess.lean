import Dag

/- A finite nondeterministic program on every proper Boolean DAG.
   Its successful runs verify all predictions, in a fixed order. -/
namespace Phase6B.Guess
open Classical Phase6B.Dag Phase6B.Guard
noncomputable section
variable {W : Type} (D : Graph W)

def suffixes : List W → List (List W)
  | [] => [[]]
  | x::l => (x::l)::suffixes l

theorem first (l : List W) : l ∈ suffixes l := by
  cases l <;> exact List.mem_cons_self

abbrev St := {s : List W // s ∈ patterns D.nodes} × {l : List W // l ∈ suffixes D.nodes}

def bits (p : St D) (x : W) := decide (x ∈ p.1.val)

def program : Program (St D) W where
  start p := bits D p D.root=true ∧ p.2.val = D.nodes
  goal p := p.2.val = []
  test p x a b q := p.2.val = x::q.2.val ∧ p.1=q.1 ∧ a=bits D p ∧ b=bits D p x
  silent _ _ := False

theorem finite : ∃ states : List (St D), ∀ p, p ∈ states := by
  refine ⟨(patterns D.nodes).attach.flatMap
    (fun s => (suffixes D.nodes).attach.map (fun l => (s,l))),?_⟩
  intro p
  exact List.mem_flatMap.mpr ⟨p.1,List.mem_attach _ _,
    List.mem_map.mpr ⟨p.2,List.mem_attach _ _,rfl⟩⟩

variable {D} {t : Input W} {p i j q : St D}

theorem join (a : Run D (program D) t p i) (b : Run D (program D) t i q) :
    Run D (program D) t p q := by
  induction a with
  | refl => exact b
  | cons e _ ih => exact .cons e (ih b)

theorem invariant (path : Run D (program D) t p q) :
    bits D p=bits D q ∧ ((program D).goal q →
      ∀ x ∈ p.2.val, t x (bits D p)=bits D p x) := by
  induction path with
  | refl =>
    refine ⟨rfl,?_⟩
    intro fin x h
    rw [show _ = [] from fin] at h
    exact False.elim (List.not_mem_nil h)
  | @cons p i q e _ ih =>
    rcases e with ⟨y,a,_,rest,same,rfl,b⟩|impossible
    · have eq : bits D p=bits D i := by
        funext x
        unfold bits
        rw [same]
      refine ⟨eq.trans ih.1,?_⟩
      intro fin x h
      rw [rest] at h
      rcases List.mem_cons.mp h with rfl|later
      · exact b
      rw [eq]
      exact ih.2 fin _ later
    · exact False.elim impossible

theorem solve_path (ini : (program D).start p) (path : Run D (program D) t p q)
    (fin : (program D).goal q) : Values D t (bits D p) := by
  intro x m
  exact (invariant path).2 fin x (by rw [ini.2]; exact m)

theorem finish (D : Graph W) (t : Input W) (p : St D)
    (sol : Values D t (bits D p)) (l : List W) (eq : p.2.val=l)
    (m : l ⊆ D.nodes) (listed : suffixes l ⊆ suffixes D.nodes) :
    ∃ q, Run D (program D) t p q ∧ (program D).goal q := by
  induction l generalizing p with
  | nil => exact ⟨p,.refl,eq⟩
  | cons x l ih =>
    have sub : suffixes l ⊆ suffixes D.nodes :=
      fun _ h => listed (List.mem_cons_of_mem _ h)
    let i : St D := (p.1,⟨l,sub (first _)⟩)
    obtain ⟨q,path,fin⟩ := ih i sol rfl (fun _ h => m (List.mem_cons_of_mem _ h)) sub
    have mem : x ∈ D.nodes := m List.mem_cons_self
    have ed : Checks D (program D) t p i := ⟨x,bits D p,mem,eq,rfl,rfl,sol x mem⟩
    exact ⟨q,.cons (.inl ed) path,fin⟩

#print axioms invariant
#print axioms finish

theorem correct (dag : Proper D) : Correct D (program D) := by
  intro t loc u sol
  obtain ⟨_,_,root,_,⟨_,earlier⟩,_⟩ := (show Proper D from dag)
  constructor
  · rintro ⟨p,q,ini,path,fin⟩
    have eq := unique D dag loc sol (solve_path ini path fin) _ root
    exact eq.trans ini.1
  · intro yes
    obtain ⟨s,hs,ag⟩ := pattern_exists D.nodes u
    let p : St D := (⟨s,hs⟩,⟨D.nodes,first _⟩)
    have agree : ∀ x ∈ D.nodes, bits D p x = u x := ag
    have ok : Values D t (bits D p) := by
      intro x m
      rw [agree x m,← sol x m]
      exact loc x m _ _ (fun y hy => agree y (earlier x m y hy).1)
    obtain ⟨q,r,fin⟩ := finish D t p ok _ rfl (fun _ m => m) (fun _ m => m)
    exact ⟨p,q,⟨(agree _ root).trans yes,rfl⟩,r,fin⟩

theorem honest (dag : Proper D) : Thrifty D (program D) := by
  intro t loc u sol _ p i j q x a ini pre mx ed post fin y hy
  have step : Checks D (program D) t i j := ⟨x,a,mx,ed⟩
  have good := solve_path ini (join pre (.cons (.inl step) post)) fin
  have e : a=bits D i := ed.2.2.1
  rw [e,← (invariant pre).1]
  obtain ⟨_,_,_,_,⟨_,earlier⟩,_⟩ := (show Proper D from dag)
  exact unique D dag loc good sol y (earlier x mx y hy).1

theorem nonempty (dag : Proper D) :
    ∃ (B : Program (St D) W) (states : List (St D)),
      Correct D B ∧ Thrifty D B ∧ ∀ q, q ∈ states := by
  obtain ⟨states,all⟩ := finite D
  exact ⟨program D,states,correct dag,honest dag,all⟩

#print axioms nonempty

end
end Phase6B.Guess
