import Semantic

/- The local, variable-size version of the SI occupancy bound. No complexity
   or pebbling results are postulated. The coverage hypothesis is explicit. -/
namespace Phase6B.LocalCount
open Phase6B.Semantic Classical
noncomputable section
variable {X Y A B Q : Type}

def total (weight : Y → Nat) : List Y → Nat
 | [] => 0
 | y::ys => weight y + total weight ys

theorem weighted_cover (rows : List X) (indices : List Y)
    (p : Y → X → Prop) (cost : Y → Nat)
    (cov : ∀ f ∈ rows, ∃ i ∈ indices, p i f)
    (cap : ∀ i ∈ indices, (select rows (p i)).length ≤ cost i) :
    rows.length ≤ total cost indices := by
  induction indices generalizing rows with
  | nil =>
    have he : rows = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro f hf
      obtain ⟨i,hi,_⟩ := cov f hf
      exact List.not_mem_nil hi)
    simp [he]
  | cons y ys ih =>
    let rest := select rows (fun f => ¬ p y f)
    have c : ∀ f ∈ rest, ∃ i ∈ ys, p i f := by
      intro f hf
      obtain ⟨hr,hn⟩ := sel_mem.mp hf
      obtain ⟨i,hi,hp⟩ := cov f hr
      rcases List.mem_cons.mp hi with eq | hy
      · subst i; contradiction
      · exact ⟨i,hy,hp⟩
    have chk : ∀ i ∈ ys, (select rest (p i)).length ≤ cost i := by
      intro i hi
      have hs : rest.Sublist rows := List.filter_sublist
      have hh : (select rest (p i)).Sublist (select rows (p i)) := hs.filter _
      exact Nat.le_trans hh.length_le (cap _ (List.mem_cons_of_mem _ hi))
    have hh := ih rest c chk
    have hk := cap y List.mem_cons_self
    have e : (select rows (p y)).length + rest.length = rows.length := split_len _ _
    rw [total]
    omega

variable [DecidableEq A]
variable {G : Program Q B} {g : A → A → A} {s z : A} {R T : B}

def charge (n h : Nat) (J : List A) := fall h (n-J.length) * fac J.length

theorem local_occupancy (si : SI G R)
    (states : List Q) (base : List A) (labels : List B)
    (records : List (List A)) (D : List (A → B))
    (bc : ∀ a, a ≠ s → a ≠ z → a ∈ base) (nb : base.Nodup)
    (valid : ∀ J ∈ records, J.Nodup ∧ J ⊆ base)
    (nd : D.Nodup)
    (domain : ∀ f ∈ D, inj f ∧ f s = R ∧ f z = T ∧ ∀ a ∈ base, f a ∈ labels)
    (cuts : ∀ f ∈ D, ∃ u ∈ states, ∃ J ∈ records, Cut G g s R u f J) :
    D.length ≤ states.length * total (charge base.length labels.length) records := by
  let good := fun u f => ∃ J ∈ records, Cut G g s R u f J
  apply cover_len D states good _ cuts
  intro u _
  let E := select D (good u)
  apply weighted_cover E records (fun J f => Cut G g s R u f J)
    (charge base.length labels.length) (fun f hf => (sel_mem.mp hf).2)
  intro J hJ
  obtain ⟨nj,sub⟩ := valid J hJ
  let todo := select base (fun x => x ∉ J)
  let D' := select E (fun f => Cut G g s R u f J)
  have eq : todo.length = base.length-J.length := rest_len nb nj sub
  have inc : D' ⊆ D := by
    intro f hf
    exact (sel_mem.mp (sel_mem.mp hf).1).1
  rw [charge,← eq]
  apply count_outside si J nj todo (sel_nd nb _) labels D' (sel_nd (sel_nd nd _) _)
  · intro f hf
    exact ⟨(domain f (inc hf)).1,(sel_mem.mp hf).2⟩
  · intro f hf e he a ha hn
    obtain ⟨_,fr,ft,_⟩ := domain f (inc hf)
    obtain ⟨_,er,et',_⟩ := domain e (inc he)
    by_cases h1 : a=s
    · subst a; exact fr.trans er.symm
    by_cases h2 : a=z
    · subst a; exact ft.trans et'.symm
    exact False.elim (hn (sel_mem.mpr ⟨bc a h1 h2,ha⟩))
  · intro f hf a ha
    exact (domain f (inc hf)).2.2.2 a (sel_mem.mp ha).1

/- This last test uses the elementary incidence fact underlying the
   disjoint-block coding. The two sides may overlap. -/
theorem dense_side {a b d l w H : Nat}
    (high : H ≤ d) (large : 6 ≤ H)
    (sides : d ≤ a+b+3) (keep : l = max a b)
    (expanded : w ≤ 32*d) : H ≤ 4*l ∧ w ≤ 160*l := by
  have aa : a ≤ l := by rw [keep]; exact Nat.le_max_left _ _
  have bb : b ≤ l := by rw [keep]; exact Nat.le_max_right _ _
  omega

#print axioms weighted_cover
#print axioms local_occupancy
#print axioms dense_side
end
end Phase6B.LocalCount
