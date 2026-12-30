import FirstBatch.I.Circuits

/-!
Finite initial segments, including the interval between the two published
cutoffs in I and VI. The generated table asks no questions on longer inputs.
-/
namespace FirstBatch.Circuits
open Phase7B Phase7B.Uniform Phase7B.Probe Phase6B.Windows Phase6B.Shift
open Classical Phase6B.Seeds
noncomputable section

def SmallTable (N : Nat) (f : Language) (a : Formula) :=
  Parallel a ∧
  (∀ n (x : Tape n) e, e.length = n → n < N → (a.eval x e = true ↔ f n x)) ∧
  (∀ n e, e.length = n → N ≤ n → a.queries n e = [])

def testWord {m} (w : Tape m) : List (Fin m) → Formula
  | [] => .literal true
  | i :: is => .both and
      (.both (fun a _ => a == w i) (.read (.cond .len (.val (m+1)) (.val i.val) .len)) (.literal true))
      (testWord w is)

theorem word_spec {m} (w : Tape m) (is : List (Fin m)) :
    Parallel (testWord w is) ∧
    (∀ (x : Tape m) (e : Env), e.length = m →
       ((testWord w is).eval x e = true ↔ ∀ i ∈ is, x i = w i)) ∧
    (∀ n (e : Env), e.length = n → m < n → (testWord w is).queries n e = []) := by
  induction is with
  | nil => exact ⟨.const _,by simp [testWord,Formula.eval],fun _ _ _ _ => rfl⟩
  | cons i is ih =>
    refine ⟨.pair _ (.pair _ (.wire _) (.const _)) ih.1,?_,?_⟩
    · intro x e he
      rw [testWord, Formula.eval,Bool.and_eq_true,ih.2.1 x e he]
      simp [Formula.eval,Term.eval,he,bits,i.isLt]
    · intro n e he hn
      have h : ¬n < m+1 := by omega
      simp [testWord,Formula.queries,Term.eval,he,h,ih.2.2 n e he hn]

theorem table_at {m} (p : Tape m → Prop) (ws : List (Tape m)) :
    ∃ a : Formula, Parallel a ∧
      (∀ (x : Tape m) (e : Env), e.length = m → (a.eval x e = true ↔ x ∈ ws ∧ p x)) ∧
      (∀ n (e : Env), e.length = n → m < n → a.queries n e = []) := by
  induction ws with
  | nil => exact ⟨.literal false,.const _,by simp [Formula.eval],fun _ _ _ _ => rfl⟩
  | cons w ws ih =>
    obtain ⟨a,pa,ca,sa⟩ := ih
    have tw := word_spec w (List.finRange m)
    refine ⟨.both or (.both and (.literal (decide (p w))) (testWord w (List.finRange m))) a,
      .pair _ (.pair _ (.const _) tw.1) pa,?_,?_⟩
    · intro x e he
      have eq : (∀ i ∈ List.finRange m, x i = w i) ↔ x = w :=
        ⟨fun h => funext (fun i => h i (fins_full _)),by rintro rfl; simp⟩
      simp only [Formula.eval,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        tw.2.1 x e he,eq,ca x e he,List.mem_cons]
      by_cases h : x=w
      · subst w; simp
      · simp [h]
    · intro n e he hn
      simp only [Formula.queries,tw.2.2 n e he hn,sa n e he hn,List.nil_append]

def branch (N : Nat) (lo hi : Formula) : Formula :=
  .both or (.both and (.lt .len (.val N)) lo)
    (.both and (.both (fun a _ => !a) (.lt .len (.val N)) (.literal false)) hi)

theorem branch_eval {n N} (x : Tape n) (e : Env) (lo hi : Formula) :
    (branch N lo hi).eval x e = if e.length < N then lo.eval x e else hi.eval x e := by
  by_cases h : e.length < N <;> simp [branch, Formula.eval,Term.eval,h]

theorem branch_trace (n N) (e : Env) (lo hi : Formula) :
    (branch N lo hi).queries n e = lo.queries n e ++ hi.queries n e := by
  simp [branch,Formula.queries]

theorem branch_parallel {a b} (n) (ha : Parallel a) (hb : Parallel b) :
    Parallel (branch n a b) :=
  .pair _ (.pair _ (.cmp ..) ha) (.pair _ (.pair _ (.cmp ..) (.const _)) hb)

theorem table (N : Nat) (f : Language) : ∃ a, SmallTable N f a := by
  induction N with
  | zero => exact ⟨.literal false,.const _,fun _ _ _ _ h => by omega,fun _ _ _ _ => rfl⟩
  | succ N ih =>
    obtain ⟨a,pa,ea,sa⟩ := ih
    obtain ⟨b,pb,eb,sb⟩ := table_at (f N) (allBits N)
    refine ⟨branch N a b,branch_parallel N pa pb,?_,?_⟩
    · intro n x e he hn
      rw [branch_eval,he]
      split
      · exact ea n x e he (by omega)
      · have h : n=N := by omega
        subst N
        exact (eb x e he).trans (and_iff_right (bit_mem x))
    · intro n e he hn
      rw [branch_trace,sa n e he (by omega),sb n e he hn,List.nil_append]

theorem test_patch {a : Formula} {f : Language} (pa : Parallel a)
    (N : Nat) (he : ∀ n, N ≤ n → ∀ x, a.eval x (Program.initialEnv n) = true ↔ f n x) :
    L f ∧ UniformAC f := by
  obtain ⟨b,pb,eb,_⟩ := table N f
  apply by_test (branch_parallel N pb pa)
  intro n x
  rw [branch_eval,show (Program.initialEnv n).length=n from rfl]
  split
  · exact eb n x _ rfl (by omega)
  · exact he n (by omega) x

end
end FirstBatch.Circuits
