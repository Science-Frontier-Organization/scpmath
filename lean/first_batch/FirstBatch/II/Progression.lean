import FirstBatch.II.Growth

/-! # Total functions, part III. Exponentially many words on a progression. -/

namespace FirstBatch.II
variable {X : Type}

def PolynomialCount (P : Lang X) :=
  ∃ c m : ℕ, 0 < c ∧ ∀ n, countAt P n ≤ ((n+1)*c)^m

def ExponentialCount (P : Lang X) :=
  ∃ c d : ℕ, 0 < d ∧ ∀ n, 2^n ≤ countAt P (c+n*d)

theorem Machine.branch [Finite X] (A : Machine X Prop) (h : ¬ A.Thin) :
    ExponentialCount A.eval := by
  classical
  unfold Machine.Thin at h
  push_neg at h
  obtain ⟨q,⟨pre,hpre⟩,⟨post,hpost⟩,u,v,hu,hv,e,ne⟩ := h
  have hd : 0 < u.length := by
    by_contra a
    have h : u.length = 0 := by omega
    exact ne ((List.eq_nil_of_length_eq_zero h).trans
      (List.eq_nil_of_length_eq_zero (e.symm.trans h)).symm)
  let C := fun b : Bool => if b then (⟨u,rfl⟩ : Word X u.length) else ⟨v,e.symm⟩
  have inj : Function.Injective C := by
    intro i j he
    cases i <;> cases j <;> simp [C,ne,Ne.symm ne] at he ⊢
  have loop : ∀ z : List Bool, A.run q (encode C z) = q := by
    intro z
    induction z with
    | nil => rfl
    | cons b z ih =>
      change A.run q ((C b).val ++ encode C z) = q
      have step : A.run q (C b).val = q := by cases b <;> simp [C,hu,hv]
      rw [Machine.run_append,step,ih]
  refine ⟨pre.length + post.length,u.length,hd,?_⟩
  intro n
  let f := fun z : Word Bool n => pre ++ encode C z.val ++ post
  have hf : ∀ z, (f z).length = pre.length+post.length+n*u.length := by
    intro z
    simp only [f,List.length_append,encode_length,z.property]
    omega
  have hg : ∀ z, A.eval (f z) := by
    intro z
    change A.run A.start (pre ++ encode C z.val ++ post) |> A.out
    rw [Machine.run_append,Machine.run_append,hpre,loop]
    exact hpost
  let g := fun z => (⟨⟨f z,hf z⟩,hg z⟩ :
    Accepted A.eval (pre.length+post.length+n*u.length))
  have gi : Function.Injective g := by
    intro z t he
    have h : f z = f t := congrArg (fun a => a.val.val) he
    exact Subtype.ext (encode_inj hd inj (List.append_cancel_left (List.append_cancel_right h)))
  have bound := Nat.card_le_card_of_injective g gi
  rwa [card_word,card_bool] at bound

theorem Reg.growth [Finite X] {P : Lang X} (h : Reg P) :
    PolynomialCount P ∨ ExponentialCount P := by
  obtain ⟨A,hA⟩ := h.machine
  have e : A.eval = P := funext fun w => propext (hA w)
  rw [← e]
  by_cases g : A.Thin
  · exact Or.inl ⟨Nat.card X + 1,Nat.card A.Q,Nat.succ_pos _,g.count⟩
  · exact Or.inr (A.branch g)

end FirstBatch.II
