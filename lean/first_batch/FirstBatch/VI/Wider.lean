import FirstBatch.I.Upper

/-! Appendix B. The auxiliary bits of H do not enter the record count. -/
namespace FirstBatch.VI
open Phase6B Phase6B.Boolean Phase6B.Explicit Phase6B.Ports Phase6B.Semantic
open Phase6B.Segments Phase6B.Eight Phase6B.Triangle Phase6B.Volume Phase6B.Frequency
open Classical Phase7B Phase7B.Uniform FirstBatch.I
noncomputable section

theorem projection_cost {m d l p : Nat} (t : List (Port m d l p)) :
    cost (t.filterMap plain) ≤ cost t := by
  have twice' (i : Fin m) (t : List (Port m d l p)) :
      i ∈ repeated (t.filterMap plain) → Port.source i ∈ repeated t := by
    induction t with
    | nil => simp [repeated]
    | cons a t ih =>
      rw [mem_rep]
      cases a with
      | source j =>
        simp only [List.filterMap_cons,plain,mem_rep]
        rintro (h | ⟨rfl,mem⟩)
        · exact Or.inl (ih h)
        · obtain ⟨z,hz,e⟩ := List.mem_filterMap.mp mem
          cases z <;> simp [plain] at e
          subst i
          exact Or.inr ⟨rfl,hz⟩
      | _ => exact fun h => .inl (ih h)
  let src : Fin m → Port m d l p := Port.source
  have nd : ((repeated (t.filterMap plain)).map src).Nodup :=
    List.pairwise_map.mpr ((repeated_nd _).imp fun h e => h (Port.source.inj e))
  unfold Phase7B.cost
  rw [← List.length_map (f:=src)]
  apply list_bound nd
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  exact twice' i t hi

def wide (n : Nat) := n / (7*step)

theorem wide_est {n u p} (big : den ≤ n) (hp : p < step) (e : lengthN u p = n) :
    1023 ≤ u ∧ wide n ≤ 8*u ∧ volume (width u) (wide n)*2^(wide n) ≤ 2^(15*u) := by
  rw [progression] at e
  have sp := step_pos
  have widepos : 0 < 7*step := Nat.mul_pos (by decide) sp
  have bound : step*u ≤ n ∧ n ≤ step*(u+1) := by rw [Nat.mul_succ]; omega
  have hu : 1023 ≤ u := by
    have a : step*1024 ≤ step*(u+1) :=
      Nat.le_trans (by rw [Nat.mul_comm];exact big) bound.2
    have := Nat.le_of_mul_le_mul_left a sp
    omega
  have a : 7 * wide n ≤ u+1 := by
    apply Nat.le_of_mul_le_mul_right _ sp
    rw [Nat.mul_comm 7,Nat.mul_assoc,Nat.mul_comm (u+1)]
    exact Nat.le_trans (Nat.div_mul_le_self _ _) bound.2
  have c : u < 7*(wide n+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=step)
    rw [Nat.mul_comm u,Nat.mul_comm 7,Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt bound.1 ((Nat.div_lt_iff_lt_mul widepos).mp (Nat.lt_succ_self _))
  have m : width u ≤ 2^97*(2*wide n) := by unfold width block; omega
  have w := sparse (p:=2^98) (u:=2^97) (k:=98) rfl rfl (by decide) m
  refine ⟨hu,by omega,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_right _ w)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem wide_lower {n} (big : den ≤ n) {Q : Type}
    (G : Graph (Fin n) Q) (ok : Reliable G (hard n))
    (qs : List Q) (pool : ∀ q, q ∈ qs) (each : ∀ x, hard n x → Cheap G (wide n) x) :
    2^(n/step) < qs.length := by
  obtain ⟨u,p,hu,hp,e,rate⟩ := choose_size
    (show 2*step+1 ≤ n by unfold den at big; have := step_pos; omega)
  obtain ⟨_,hk,w⟩ := wide_est big hp e
  apply Nat.lt_of_not_ge
  intro sm
  let A := relabel e G
  have cap := count_general (loss:=15*u) (Nat.le_refl _) hu A (faithful e hp big G ok) qs pool
    (Nat.le_trans sm (Nat.pow_le_pow_right (by decide) rate)) hk w
  have all (x) (hx : x ∈ domain u p) : DataBudget A (wide n) x := by
    have good := (hard_iff big hp e x).mpr ((positive_iff x).mp hx)
    obtain ⟨t,r,b⟩ := (cheap_iff e G x _).mpr (each _ good)
    exact ⟨t,r,Nat.le_trans (projection_cost t) b⟩
  have sub : (domain u p).length ≤ (select (domain u p) (DataBudget A (wide n))).length :=
    list_bound (positive_nd ..) (fun x hx => sel_mem.mpr ⟨hx,all x hx⟩)
  have bad := Nat.le_trans (Nat.mul_le_mul (show 2^1 ≤ 2^(32*u-15*u-13) from
    Nat.pow_le_pow_right (by decide) (by omega)) sub) cap
  have := inhabited u p
  omega

theorem appendixB : ¬ Limited wide hard := by
  rintro ⟨P,b,eq⟩
  obtain ⟨s,poly,h⟩ := P.family.compile _ b
  change P.family.language=hard at eq
  rw [eq] at h
  obtain ⟨N,big,small⟩ := eventual s poly
  obtain ⟨Q,G,qs,pool,size,ok,all⟩ := h N
  exact Nat.not_lt_of_ge (Nat.le_trans size (Nat.le_trans (Nat.le_add_right ..)
    (small N (Nat.le_refl _)))) (wide_lower big G ok qs pool all)

#print axioms wide_lower
#print axioms appendixB
end
end FirstBatch.VI
