import FirstBatch.VI.SweepTable
import TapeCompiler

/-! # VI. Deterministic finite rule search on the two-track machine

The search returns the first applicable rule with the specified answer.
Its output encoding is a parameter so terminal configurations can also
retain a complete output address. -/

namespace FirstBatch.VI.DetTape
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Sweep

variable {A : Machine} {n v : ℕ} {x : Tape n} {q r : A.Config n}
  {s t : List (Fin n)}

def seek (A : Machine) (F : ℕ → Raw → ℕ) (n : ℕ) (u : Raw) (ans : Option Bool) :
    List (Rule A.controls) → ℕ
  | [] => 2
  | a::ls =>
    if a.answer = ans then
      if A.valid n u a then F n (u.step (A.radix n) a) else seek A F n u ans ls
    else seek A F n u ans ls

variable {F : ℕ → Raw → ℕ} {u : Raw} {ans : Option Bool} {a : Rule A.controls}

lemma seek_first (A : Machine) (F : ℕ → Raw → ℕ) (n : ℕ) (u : Raw)
    (ans : Option Bool) (ls : List (Rule A.controls)) :
    (seek A F n u ans ls = 2 ∧ ∀ a ∈ ls, A.valid n u a → a.answer ≠ ans) ∨
    (∃ a ∈ ls, A.valid n u a ∧ a.answer = ans ∧
      seek A F n u ans ls = F n (u.step (A.radix n) a)) := by
  induction ls with
  | nil => exact .inl ⟨rfl,by simp⟩
  | cons a ls ih =>
    by_cases h : a.answer = ans ∧ A.valid n u a
    · exact .inr ⟨a,List.mem_cons_self,h.2,h.1,by rw [seek,if_pos h.1,if_pos h.2]⟩
    have e : seek A F n u ans (a::ls) = seek A F n u ans ls := by
      rw [seek]
      split
      · rename_i ea
        rw [if_neg (fun hv => h ⟨ea,hv⟩)]
      · rfl
    rw [e]
    rcases ih with ⟨he,hno⟩|⟨b,hb,hv,ha,he⟩
    · refine .inl ⟨he,?_⟩
      intro b hb hv ha
      rcases List.mem_cons.mp hb with rfl|hm
      · exact h ⟨ha,hv⟩
      · exact hno b hm hv ha
    · exact .inr ⟨b,List.mem_cons_of_mem _ hb,hv,ha,he⟩

lemma seek_found (h : seek A F n u ans A.rules ≠ 2) :
    ∃ a ∈ A.rules, A.valid n u a ∧ a.answer = ans ∧
      seek A F n u ans A.rules = F n (u.step (A.radix n) a) :=
  (seek_first ..).resolve_left (fun hs => h hs.1)

lemma same_view (h : Deterministic A) {b : Rule A.controls}
    (ha : a ∈ A.rules) (hb : b ∈ A.rules) (va : A.valid n u a) (vb : A.valid n u b) :
    a.answer.isSome = b.answer.isSome ∧ (a.answer = b.answer → a = b) :=
  h a ha b hb (Fin.ext (va.1.symm.trans vb.1)) (va.2.trans vb.2.symm)

lemma seek_exact (h : Deterministic A) (ha : a ∈ A.rules) (va : A.valid n u a)
    (he : a.answer = ans) (F : ℕ → Raw → ℕ) :
    seek A F n u ans A.rules = F n (u.step (A.radix n) a) := by
  rcases seek_first A F n u ans A.rules with ⟨_,hn⟩ | ⟨b,hb,vb,eb,hf⟩
  · exact (hn a ha va he).elim
  have eq := (same_view h ha hb va vb).2 (he.trans eb.symm)
  rw [eq,hf]

lemma no_silent (h : Deterministic A) (ha : a ∈ A.rules) (va : A.valid n u a)
    {b : Bool} (he : a.answer = some b) (F : ℕ → Raw → ℕ) :
    seek A F n u none A.rules = 2 := by
  rcases seek_first A F n u none A.rules with ⟨e,_⟩ | ⟨c,hc,vc,ec,_⟩
  · exact e
  have e := (same_view h ha hc va vc).1
  rw [he,ec] at e
  contradiction

def Arithmetic (F : ℕ → Raw → ℕ) : Prop :=
  ∀ {f : Env → Raw}, Fields f → Num (fun e => F e.length (f e))

lemma seek_num (hF : Arithmetic F) {f : Env → Raw} (hf : Fields f)
    (ans : Option Bool) (ls : List (Rule A.controls)) :
    Num (fun e => seek A F e.length (f e) ans ls) := by
  induction ls with
  | nil => exact Num.k 2
  | cons a ls ih =>
    by_cases he : a.answer = ans
    · simp only [seek,if_pos he]
      have hv : Pred (fun e => A.valid e.length (f e) a) :=
        (hf.1.eq (Num.k a.source.val)).meet (view_pred A.radix_num hf a.see)
      exact hv.pick (hF (A.step_fields hf a)) ih
    · simp only [seek,if_neg he]
      exact ih

lemma raw_fields (A : Machine) : Fields (fun e => Raw.unpack (A.radix e.length) e.here) := by
  have r := A.radix_num
  have j := state.sub (Num.k 3)
  exact ⟨((j.div r).div r).div r,((j.div r).div r).mod r,(j.div r).mod r,j.mod r⟩

lemma initial_fields : Fields (fun _ => ⟨0,1,0,0⟩) :=
  ⟨Num.k 0,Num.k 1,Num.k 0,Num.k 0⟩

end FirstBatch.VI.DetTape
