import FirstBatch.I.FlatInput

/-! # I, §3 — exact cardinality over ordinary N-bit strings -/

namespace FirstBatch.I.Flat
open Phase6B Phase6B.Semantic Phase6B.Boolean Phase6B.Ports Phase6B.Explicit
open Phase6B.Shift Phase6B.Seeds Phase6B.Windows Phase6B.Frequency Phase7B
noncomputable section

variable {n u p : ℕ}

theorem list_card {A : Type} (l : List A) (P : A → Prop) (nd : l.Nodup)
    (h : ∀ x, x ∈ l ↔ P x) : Nat.card {x // P x} = l.length := by
  classical
  have c : Nat.card {x // P x} = Nat.card {x // x ∈ l.toFinset} :=
    Nat.card_congr <| Equiv.subtypeEquivRight fun x =>
      (h x).symm.trans List.mem_toFinset.symm
  rw [c,Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup nd]

theorem flat_card (e : lengthN u p = n) (U : Tape n → Prop) (V : Word (Inputs u p) → Prop)
    (h : ∀ w, U (wordOf e w) ↔ V w) :
    Nat.card {x // U x} = Nat.card {w // V w} :=
  (Nat.card_congr <| (binary e).subtypeEquiv (p := V) (q := U) (fun w => (h w).symm)).symm

def Y (n : ℕ) := Nat.card {x : Tape n // f n x}

theorem Y_eq_domain (hn : 2*step+1 ≤ n) (hp : p < step) (e : lengthN u p = n) :
    Y n = (domain u p).length :=
  (flat_card e _ _ (binary_iff hn hp e)).trans (list_card _ _ (positive_nd ..) positive_iff)

/-- Formula (4) without division. -/
theorem equation4 (hn : 2*step+1 ≤ n) (hp : p < step) (e : lengthN u p = n) :
    2^(4*u) * Y n = 2^(degreeN*(4*u+degreeN*width u)) * 2^p * 2^(width u) := by
  rw [Y_eq_domain hn hp e,domain,positive_count (d := degreeN) (by decide),seed_len,
    Nat.mul_comm (4*u+degreeN*width u) degreeN]

theorem Y_large (hn : 2*step+1 ≤ n) : Y n = 2^(n-1-4*units n) := by
  obtain ⟨_,hp,e⟩ := exact_layout hn
  apply Nat.mul_left_cancel (Nat.two_pow_pos (4*units n))
  rw [equation4 hn hp e, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  apply congrArg (fun k : ℕ => (2:ℕ)^k)
  unfold lengthN at e
  have h : 1 ≤ degreeN := by decide
  have b := Nat.le_mul_of_pos_left (4*units n+degreeN*width (units n)) h
  omega

theorem even_iff (x : Tape (n+1)) :
    parity (List.finRange (n+1)) x = false ↔ x 0 = parity (List.finRange n) (Fin.tail x) := by
  rw [List.finRange_succ]
  change (x 0 ^^ parity ((List.finRange n).map Fin.succ) x) = false ↔ _
  rw [parity_map]
  change (x 0 ^^ parity (List.finRange n) (Fin.tail x)) = false ↔ _
  cases x 0 <;> cases parity (List.finRange n) (Fin.tail x) <;> decide

def evenEquiv (n : ℕ) :
    {x : Tape (n+1) // parity (List.finRange (n+1)) x = false} ≃ Tape n where
  toFun x := Fin.tail x.val
  invFun y := ⟨Fin.cons (α := fun _ => Bool) (parity (List.finRange n) y) y, by
    rw [even_iff]
    simp [Fin.tail]⟩
  left_inv x := by
    apply Subtype.ext
    change Fin.cons (α := fun _ => Bool)
      (parity (List.finRange n) (Fin.tail x.val)) (Fin.tail x.val) = x.val
    rw [←(even_iff x.val).mp x.property]
    exact Fin.cons_self_tail _
  right_inv y := by
    funext i
    exact Fin.cons_succ (α := fun _ => Bool) (parity (List.finRange n) y) y i

/-- Empty input is accepted. At each other short length, exactly half the inputs pass. -/
theorem Y_short (hn : n < 2*step+1) : Y n = 2^(n-1) := by
  have h : Y n = Nat.card {x : Tape n // parity (List.finRange n) x = false} :=
    Nat.card_congr <| Equiv.subtypeEquivRight (short hn)
  rw [h]
  cases n with
  | zero =>
    rw [Nat.zero_sub,Nat.pow_zero,Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance,⟨⟨fun _ => false,rfl⟩⟩⟩
  | succ n =>
    rw [Nat.card_congr (evenEquiv n),Nat.succ_sub_one]
    change Nat.card (Fin n → Bool) = _
    rw [Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    simp

theorem Y_pos (n : ℕ) : 0 < Y n := by
  rcases lt_or_ge n (2*step+1) with h|h
  · rw [Y_short h]
    exact Nat.two_pow_pos _
  · rw [Y_large h]
    exact Nat.two_pow_pos _

end
end FirstBatch.I.Flat
