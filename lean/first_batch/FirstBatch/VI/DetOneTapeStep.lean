import FirstBatch.VI.DetOneTapeSyntax

/-! # Exact forward and backward simulation of a table transition -/
namespace FirstBatch.VI.OneTape
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine

namespace Machine
variable {A : Machine} {R : Reader} {n i q v : ℕ} {s u : A.State n}
  {x : Tape n} {t w : List (Fin n)} {b : Bool} {r : Row A.controls}

lemma enabled_iff :
    A.enabled n s b u ↔ ¬ A.work.accepts n s.2 ∧ ∃ r ∈ A.rows,
      A.test n s.1.val (A.work.raw n s.2) b r ∧ A.target n s r = u := by
  constructor
  · rintro (⟨a,r,h,m,y,e⟩ | ⟨a,r,h,m,y,e⟩)
    · exact ⟨a,r,h,(test_iff ..).mpr ⟨m,.inl y⟩,e⟩
    exact ⟨a,r,h,(test_iff ..).mpr ⟨m,.inr y⟩,e⟩
  · rintro ⟨a,r,h,t,e⟩
    obtain ⟨m,y|y⟩ := (test_iff ..).mp t
    · exact .inl ⟨a,r,h,m,y,e⟩
    exact .inr ⟨a,r,h,m,y,e⟩

def agrees (A : Machine) (R : Reader) {n : ℕ} (s : A.State n) (b : Bool) (v : ℕ)
    (u : A.State n) : Prop :=
  R.dest n s.1.val (A.work.code n s.2) v b = A.work.code n u.2 ∧
  R.step n s.1.val (A.work.code n s.2) v b = u.1.val

namespace Compiled

lemma maps (c : Compiled A R) (a : ¬ A.work.accepts n s.2)
    (ok : A.test n s.1.val (A.work.raw n s.2) b r)
    (e : A.select n s.1.val (A.work.raw n s.2) b A.rows v =
      A.useRow n s.1.val (A.work.raw n s.2) b r) :
    A.agrees R s b v (A.target n s r) := by
  rw [agrees,c.dest,c.step,ready s a,e,allowed s ok]
  exact ⟨rfl,rfl⟩

theorem push (c : Compiled A R) (h : A.enabled n s b u) :
    live (A.work.code n s.2) ∧ ∃ v, v < R.shell.branching n ∧ A.agrees R s b v u := by
  obtain ⟨a,r,hr,ok,rfl⟩ := enabled_iff.mp h
  obtain ⟨v,hv,e⟩ := choose (A:=A) hr n s.1.val (A.work.raw n s.2) b
  have := (A.work.code_live n s.2 a).1
  exact ⟨by unfold live;omega,v,Nat.lt_of_lt_of_le hv (c.choices n),c.maps a ok e⟩

theorem pull (c : Compiled A R) (l : live (A.work.code n s.2))
    (h : R.dest n s.1.val (A.work.code n s.2) v b ≠ 2) :
    ∃ u, A.enabled n s b u ∧ A.agrees R s b v u := by
  have a := mt (A.work.code_one n s.2).mpr l.1
  rw [c.dest,ready s a] at h
  rcases selected A A.rows n s.1.val (A.work.raw n s.2) b v with bad|⟨r,hr,e⟩
  · rw [bad] at h
    exact (h rfl).elim
  by_cases ok : A.test n s.1.val (A.work.raw n s.2) b r
  · exact ⟨_,enabled_iff.mpr ⟨a,r,hr,ok,rfl⟩,c.maps a ok e⟩
  rw [e,useRow,if_neg ok] at h
  exact (h rfl).elim

lemma initial (c : Compiled A R) (n v : ℕ) (b : Bool) :
    R.dest n 0 0 v b = A.work.code n (A.init n).2 ∧ R.step n 0 0 v b = 0 := by
  rw [c.dest,c.step,begin_dispatch]
  exact ⟨rfl,rfl⟩

end Compiled

lemma internal (h : (A.system n).internal s u) :
    A.enabled n s (bits x s.1.val) u := by
  rcases h with a|⟨a,z⟩
  · exact .inl a
  rw [a,no_bit]
  exact .inr z

lemma query {j : Fin n} (h : (A.system n).query s j (x j) u) :
    A.enabled n s (bits x s.1.val) u ∧ ask n s.1.val = [j] := by
  obtain ⟨h,z⟩ := h
  simp only [h,bits,dif_pos j.isLt,ask]
  exact ⟨.inr z,trivial⟩

lemma attach (h : A.enabled n s (bits x s.1.val) u)
    (p : (A.system n).Run x u t) :
    ∃ w, (A.system n).Run x s w ∧ w.Sublist (ask n s.1.val ++ t) := by
  rcases h with y|z
  · exact ⟨_,.silent (.inl y) p,List.sublist_append_right ..⟩
  by_cases a : s.1.val < n
  · rw [bits,dif_pos a] at z
    rw [ask,dif_pos a]
    exact ⟨_,.probe (i:=⟨_,a⟩) ⟨rfl,z⟩ p,.refl _⟩
  · rw [bits,dif_neg a] at z
    exact ⟨_,.silent (.inr ⟨by omega,z⟩) p,List.sublist_append_right ..⟩

end Machine
end FirstBatch.VI.OneTape
