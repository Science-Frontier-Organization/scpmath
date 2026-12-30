import FirstBatch.I.Finite
import Allowance

/-! VI, Lemmas 4.6–4.7. Below a fixed cutoff the patched program
may read a position more than once. The verified constant-elimination
theorem removes the resulting bounded charge. -/
namespace FirstBatch.VI
open Phase7B Phase7B.Uniform Phase7B.Probe FirstBatch.Circuits

theorem windows {K : Nat → Nat} (h : ∀ n, K n ≤ n) (f : Language) :
    changed K (changed K f) = changed (fun n => K (K n)) f := by
  funext n x
  unfold changed
  rw [window_comp (h (K n)) x]

def patch (N : Nat) (a : Formula) (P : Program) : Program where
  power := P.power
  guesses := P.guesses
  guard := branch N a P.guard
  yes := .cond .len (.val N) (.val 1) P.yes
  no := .cond .len (.val N) (.val 2) P.no

variable {N n : Nat} {a : Formula} {P : Program} {f g : Language} {k : Nat → Nat}

theorem local_eq {A B : Rules} {x : Tape n} (c : A.cap n = B.cap n)
    (d : A.choices n = B.choices n) (r : ∀ q v, A.reads n q v = B.reads n q v)
    (j : ∀ q v, A.jump x q v = B.jump x q v) {i q t}
    (h : Goes A x i q t) : Goes B x i q t := by
  induction h with
  | done => exact .done
  | @go i q v t hq l hv _ ih =>
    rw [r]
    exact .go (c ▸ hq) l (d ▸ hv) (by rw [←j]; exact ih)

theorem patch_long (ha : SmallTable N f a) (hn : N ≤ n)
    (x : Tape n) (t) : Success (patch N a P) x t ↔ Success P x t := by
  have r (q v) : (ordinary (patch N a P)).reads n q v = (ordinary P).reads n q v := by
    change (branch N a P.guard).queries n (regs n q v) = _
    rw [branch_trace,ha.2.2 n _ rfl hn,List.nil_append]
    rfl
  have j (q v) : (ordinary (patch N a P)).jump x q v = (ordinary P).jump x q v := by
    simp only [ordinary,patch,branch_eval,regs,if_neg (Nat.not_lt.mpr hn)]
    split <;> simp [Term.eval,Nat.not_lt.mpr hn]
  rw [counted,counted]
  exact ⟨fun ⟨i,h⟩ => ⟨i,local_eq (A:=ordinary (patch N a P)) (B:=ordinary P) rfl rfl r j h⟩, fun ⟨i,h⟩ =>
    ⟨i,local_eq (A:=ordinary P) (B:=ordinary (patch N a P)) rfl rfl (fun q v => (r q v).symm) (fun q v => (j q v).symm) h⟩⟩

theorem patch_short (ha : SmallTable N f a) (hn : n < N) (x : Tape n) :
    (patch N a P).language n x ↔ f n x := by
  classical
  let A := patch N a P
  have j (v : Nat) : (ordinary A).jump x 0 v = if f n x then 1 else 2 := by
    have e := ha.2.1 n x (regs n 0 v) rfl hn
    simp only [A,ordinary,patch,branch_eval,show (regs n 0 v).length=n from rfl,if_pos hn,e]
    by_cases h : f n x <;> simp [h,Term.eval,regs,hn]
  rw [Success.language]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨_,p⟩ := (counted A x t).mp ht
    cases p with
    | @go i q v t hq l hv w =>
      apply Classical.byContradiction
      intro no
      exact w.not_two ((j v).trans (if_neg no))
  · intro yes
    have u : 0 < (ordinary A).cap n := Nat.lt_trans (by decide) (A.room n)
    have v : 0 < (ordinary A).choices n := Nat.pow_pos (by omega)
    exact ⟨_,(counted A x _).mpr ⟨1,Goes.go u init_live v
      (t:=[]) (by rw [j,if_pos yes]; exact .done)⟩⟩

def TailEq (f g : Language) := ∃ N, ∀ n, N ≤ n → ∀ x, f n x ↔ g n x

theorem TailEq.symm (e : TailEq f g) : TailEq g f :=
  ⟨e.choose,fun n h x => (e.choose_spec n h x).symm⟩

theorem patch_language (ha : SmallTable N g a)
    (e : ∀ n, N ≤ n → ∀ x, P.language n x ↔ g n x) :
    (patch N a P).language = g := by
  funext n x
  apply propext
  rcases Nat.lt_or_ge n N with h|h
  · exact patch_short ha h x
  · rw [← e n h x,Success.language,Success.language]
    exact exists_congr (fun _ => patch_long ha h x _)

theorem patch_L (e : TailEq f g) (h : L f) : L g := by
  obtain ⟨P,d,rfl⟩ := h
  obtain ⟨N,e⟩ := e
  obtain ⟨a,ha⟩ := table N g
  exact ⟨patch N a P,d,patch_language ha e⟩

theorem patch_budget (e : TailEq f g) (h : Limited k f) : Limited k g := by
  obtain ⟨P,b,rfl⟩ := h
  obtain ⟨N,e⟩ := e
  obtain ⟨a,ha⟩ := table N g
  rw [← add_constant k N]
  refine ⟨patch N a P,?_,patch_language ha e⟩
  intro n x hx
  rcases Nat.lt_or_ge n N with hn|hn
  · obtain ⟨t,ht⟩ := hx
    exact ⟨t,ht,Nat.le_trans (total_cost t) (Nat.le_trans (Nat.le_of_lt hn) (Nat.le_add_left ..))⟩
  · have ok : P.language n x := by
      obtain ⟨t,ht⟩ := hx
      exact ⟨t,(patch_long ha hn x t).mp ht⟩
    obtain ⟨t,ht,hk⟩ := b n x ok
    exact ⟨t,(patch_long ha hn x t).mpr ht,Nat.le_trans hk (Nat.le_add_right ..)⟩

theorem lemma47 (e : TailEq f g) (k) :
    (Limited k f ↔ Limited k g) ∧ (L f ↔ L g) :=
  ⟨⟨patch_budget e,patch_budget e.symm⟩,⟨patch_L e,patch_L e.symm⟩⟩

#print axioms lemma47
end FirstBatch.VI
