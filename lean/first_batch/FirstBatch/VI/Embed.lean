import FirstBatch.VI.Network

namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Boolean
noncomputable section

namespace Network
open Circuits


def space (d n : ℕ) := (n+2)^(d+1)

def asNet (t : Tree) (d n : ℕ) : Net where
  inputs := n
  slots := space d n
  get
    | .field q, k, p, _ => inspect t q n k p
    | .source, k, p, i => p + pitch d n k * i

variable {t g : Tree} {n d : ℕ} {xs : List ℕ}

lemma space_ge (n d : ℕ) : n ≤ space d n :=
  (Nat.le_add_right n 2).trans ((Nat.pow_one (n+2)).symm.le.trans
    (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ d+1)))

theorem fire_at (ht : t.within d n) (h : follow t xs = some g) (x : Tape n) (u : ℕ → Bool)
    (sub : ∀ i c, nextGate g i = some c → u (address n (xs ++ [i])) = c.eval x) :
    (asNet t d n).fire x xs.length (address n xs) u = g.eval x := by
  have atPath (q) := (inspect_path q ht h).2.2
  obtain ⟨l,lt,_⟩ := inspect_path .kind ht h
  have lt' : address n xs < space d n :=
    lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega : xs.length ≤ d+1))
  have shape := (follow_shape ht h).2.2
  simp only [Net.fire,asNet,atPath,pitch_eq l,if_pos lt',←address_child]
  cases g with
  | const b => cases b <;> rfl
  | input i =>
    change (if i < n then bits x i else false) = bits x i
    by_cases e : i < n <;> simp [bits,e]
  | pair op a b =>
    have ha := sub 0 a rfl
    have hb := sub 1 b rfl
    change decide ((op (u _) (u _)).toNat = 1) = op (a.eval x) (b.eval x)
    rw [ha,hb]
    cases op (a.eval x) (b.eval x) <;> rfl
  | fan par r f =>
    rw [Tree.within] at shape
    have room := shape.2.1.trans (space_ge n d)
    have eq (i) (hi : i < r) := sub i (f i) (by simp [nextGate,hi])
    cases par <;> simp only [label,Bool.false_eq_true,if_false,if_true,Tree.eval,
      Bool.not_true,Bool.not_false,min_eq_left room]
    all_goals apply fold_eq; exact eq

lemma no_child (ht : g.within 0 n) (i c) : nextGate g i ≠ some c := by
  cases g <;> simp_all [Tree.within,nextGate]

theorem eval_at (ht : t.within d n) (h : follow t xs = some g)
    (x : Tape n) (r : ℕ) (hdepth : xs.length + r = d) :
    (asNet t d n).eval x r xs.length (address n xs) = g.eval x := by
  induction r generalizing xs g with
  | zero =>
    rw [Net.eval]
    apply fire_at ht h
    have sh := (follow_shape ht h).2.2
    rw [show d-xs.length = 0 by omega] at sh
    exact fun i c e => False.elim (no_child sh i c e)
  | succ r ih =>
    rw [Net.eval]
    apply fire_at ht h
    intro i c e
    have f : follow t (xs ++ [i]) = some c := by rw [follow_child,h]; exact e
    have q := ih f (by simp; omega)
    rw [List.length_append,List.length_singleton] at q
    exact q

theorem asNet_correct (ht : t.within d n) (x : Tape n) :
    (asNet t d n).eval x d 0 0 = t.eval x :=
  eval_at (xs:=[]) ht rfl x d (Nat.zero_add _)

#print axioms asNet_correct
end Network
end
end FirstBatch.VI
