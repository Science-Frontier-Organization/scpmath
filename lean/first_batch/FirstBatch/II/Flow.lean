import FirstBatch.II.Routes
import Mathlib.Algebra.Order.Ring.Int

/-!
# Lemma 2 for arbitrary finite directed multigraphs, part II

An integral flow is a set of used edges. A maximum flow has no residual
path. Reachability then exhibits a cut of exactly its size. Repeated
removal of a simple path in the support gives a disjoint packing.
-/

namespace FirstBatch.II.Arcs
open Finset

variable {V E : Type} [Fintype E] {G : Arcs V E}
  {s t : V} {f : E → Bool} {k : ℕ}

noncomputable def flag (P : V → Prop) (v : V) : ℤ := by
  classical
  exact if P v then 1 else 0

@[simp] theorem flag_yes {P : V → Prop} {v : V} (h : P v) : flag P v = 1 := by
  simp [flag,h]

@[simp] theorem flag_no {P : V → Prop} {v : V} (h : ¬ P v) : flag P v = 0 := by
  simp [flag,h]

theorem Flow.flag_eq (h : G.Flow s t f k) {P : V → Prop} (hs : P s) (ht : ¬ P t) :
    G.balance f (flag P) = k := by rw [h,flag_yes hs,flag_no ht]; simp

theorem Flow.bound (h : G.Flow s t f k) (hne : s ≠ t) : k ≤ Fintype.card E := by
  let P := fun v => s = v
  have b : G.balance f (flag P) ≤ ∑ _e : E, (1:ℤ) := by
    apply sum_le_sum
    intro e _
    unfold dropV flag
    split_ifs <;> omega
  rw [h.flag_eq (P := P) rfl hne] at b
  simpa using b

theorem zeroFlow (G : Arcs V E) (s t : V) : G.Flow s t (fun _ => false) 0 := by
  intro φ
  simp [balance]

theorem maximal (G : Arcs V E) {s t : V} (hne : s ≠ t) :
    ∃ k f, G.Flow s t f k ∧ ¬ (G.residual f).Reach (fun _ => True) s t := by
  classical
  let P := fun n => ∃ f, G.Flow s t f n
  let m := Nat.findGreatest P (Fintype.card E)
  have hm : P m := Nat.findGreatest_spec (P := P) (Nat.zero_le _) ⟨_,G.zeroFlow s t⟩
  obtain ⟨f,hf⟩ := hm
  refine ⟨m,f,hf,?_⟩
  intro g
  obtain ⟨p,_⟩ := g.path
  have h := hf.augment p
  have bad : m + 1 ≤ m := Nat.le_findGreatest (P := P) (h.bound hne) ⟨_,h⟩
  omega

theorem Flow.support_path (h : G.Flow s t f (k+1)) :
    ∃ p : G.Path s t, ∀ e, e ∈ p.val → f e = true := by
  let P := G.Reach (fun e => f e = true) s
  suffices P t from this.path
  by_contra ht
  have hs : P s := Reach.refl G _ _
  have b : G.balance f (flag P) ≤ 0 := by
    apply Finset.sum_nonpos
    intro e _
    split
    next he =>
      by_cases hp : P (G.tail e)
      · have hq : P (G.head e) := Reach.step hp he
        rw [dropV,flag_yes hp,flag_yes hq]
        omega
      · rw [dropV,flag_no hp]
        unfold flag
        split <;> omega
    · exact le_rfl
  rw [h.flag_eq hs ht] at b
  omega

def Packing (G : Arcs V E) (s t : V) (f : E → Bool) (k : ℕ) :=
  ∃ p : Fin k → G.Path s t, (∀ i e, e ∈ (p i).val → f e = true) ∧
    (∀ i j e, e ∈ (p i).val → e ∈ (p j).val → i = j)

theorem Flow.pack (h : G.Flow s t f k) : G.Packing s t f k := by
  classical
  induction k generalizing f with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := h.support_path
    obtain ⟨q,hq,disjoint⟩ := ih (h.remove p hp)
    have rest : ∀ i e, e ∈ (q i).val → e ∉ p.val ∧ f e = true := by
      intro i e he
      have g := hq i e he
      by_cases a : e ∈ p.val
      · simp [toggle,a,hp e a] at g
      · exact ⟨a,by simpa [toggle,a] using g⟩
    let z : Fin (k+1) → G.Path s t := Fin.cases p q
    refine ⟨z,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hp
      · simpa [z] using (show ∀ e, e ∈ (q i).val → f e = true from
          fun e g => (rest i e g).2)
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp only [z,Fin.cases_zero,Fin.cases_succ] <;> intro e a b
      · trivial
      · exact False.elim ((rest j e b).1 a)
      · exact False.elim ((rest i e a).1 b)
      · exact congrArg Fin.succ (disjoint i j e a b)

def Cuts (G : Arcs V E) (s t : V) (C : Finset E) :=
  ∀ p : G.Path s t, ∃ e ∈ C, e ∈ p.val

theorem Flow.cut (h : G.Flow s t f k)
    (hn : ¬ (G.residual f).Reach (fun _ => True) s t) :
    ∃ C : Finset E, G.Cuts s t C ∧ C.card = k := by
  classical
  let P := (G.residual f).Reach (fun _ => True) s
  have hs : P s := Reach.refl _ _ _
  have step : ∀ e, P ((G.residual f).tail e) → P ((G.residual f).head e) :=
    fun _ h => Reach.step h trivial
  let C := univ.filter fun e => P (G.tail e) ∧ ¬ P (G.head e)
  refine ⟨C,?_,?_⟩
  · intro p
    obtain ⟨e,he,a⟩ := p.property.1.cross P hs hn
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,a⟩,he⟩
  · have a : G.balance f (flag P) = (C.card : ℤ) := by
      unfold balance
      unfold C
      rw [← Finset.sum_boole]
      apply sum_congr rfl
      intro e _
      have g := step e
      cases he : f e <;> simp only [residual,he,if_true,Bool.false_eq_true,if_false] at g <;>
        by_cases hu : P (G.tail e) <;> by_cases hv : P (G.head e) <;>
        simp_all [dropV,flag]
    rw [h.flag_eq hs hn] at a
    exact_mod_cast a.symm

theorem cut_pack (G : Arcs V E) {s t : V} (hne : s ≠ t) (path : Nonempty (G.Path s t)) :
    ∃ C : Finset E, G.Cuts s t C ∧ 0 < C.card ∧
      ∃ p : Fin C.card → G.Path s t, ∀ i j e, e ∈ (p i).val → e ∈ (p j).val → i = j := by
  obtain ⟨k,f,h,hn⟩ := G.maximal hne
  obtain ⟨C,hc,rfl⟩ := h.cut hn
  obtain ⟨p,_,hp⟩ := h.pack
  obtain ⟨w⟩ := path
  obtain ⟨e,he,_⟩ := hc w
  exact ⟨C,hc,card_pos.mpr ⟨e,he⟩,p,hp⟩

end FirstBatch.II.Arcs
