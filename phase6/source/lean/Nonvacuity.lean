import Semantic

/- A finite correct program in the exact model of the state lower bound.
   Also instantiate the expensive base, independent of asymptotic external results. -/
namespace Phase6B.Nonvacuity
open Phase6B.Semantic Classical
noncomputable section
variable {B : Type} {R T : B} {t : B → B → B}

def collect (R T : B) : Program (B → Prop) B where
  init := fun x => x = R
  accept := fun x => x = T
  edge := fun p x y z q =>
    p x ∧ p y ∧ (q = (fun b => p b ∨ b = z) ∨
                    (z = T ∧ q = (fun b => b = T)))

theorem invariant {p : B → Prop} (r : Reach (collect R T) t p)
    {K : B → Prop} (cl : Closed t R K) : ∀ x, p x → K x := by
  induction r with
  | root =>
    intro x hx
    change x=R at hx
    exact hx.symm ▸ cl.1
  | @step p q x y _ rule ih =>
    have step := cl.2 x y (ih _ rule.1) (ih _ rule.2.1)
    intro b hb
    rcases rule.2.2 with h | ⟨hz,h⟩
    · rw [h] at hb
      exact hb.elim (ih b) (fun eq => eq.symm ▸ step)
    · rw [h] at hb
      change b=T at hb
      rw [hb,← hz]
      exact step

theorem sound (R T : B) : Sound (collect R T) R T := by
  intro t r K cl
  exact invariant r cl T rfl

theorem incremental (R T : B) : PrefixSI (collect R T) R := by
  apply (prefix_equivalence (collect R T) R).mpr
  intro t u x y z v r e K c
  exact ⟨invariant r c _ e.1, invariant r c _ e.2.1⟩

theorem progress (g : Generates t R T) (p : B → Prop) (pr : p R)
    (pt : ¬p T) (r : Reach (collect R T) t p)
    (left : List B) (all : ∀ b, ¬p b → b ∈ left) :
    Reach (collect R T) t (collect R T).accept := by
  generalize eq : left.length = n
  induction n using Nat.strongRecOn generalizing p left with
  | ind n ih =>
    obtain ⟨x,y,hx,hy,fresh⟩ : ∃ x y, p x ∧ p y ∧ ¬p (t x y) := by
      apply Classical.byContradiction
      intro no
      exact pt (g p ⟨pr, fun x y hx hy =>
        Classical.byContradiction (fun h => no ⟨x,y,hx,hy,h⟩)⟩)
    by_cases end_now : t x y = T
    · exact Reach.step (x:=x) (y:=y) r ⟨hx,hy,.inr ⟨end_now,rfl⟩⟩
    let more := fun b => p b ∨ b = t x y
    have mem := all _ fresh
    have lt : (left.erase (t x y)).length < n := by
      have := List.length_pos_of_mem mem
      rw [List.length_erase_of_mem mem]
      omega
    refine ih _ lt more (.inl pr) (fun h => h.elim pt (fun e => end_now e.symm))
      (Reach.step (x:=x) (y:=y) r ⟨hx,hy,.inl rfl⟩) (left.erase (t x y)) ?_ rfl
    intro b nb
    exact (List.mem_erase_of_ne (show b ≠ t x y from fun e => nb (.inr e))).mpr
      (all b (fun h => nb (.inl h)))

theorem complete (ne : R ≠ T) (xs : List B) (all : ∀ b, b ∈ xs) :
    Complete (collect R T) R T := by
  intro t gen
  exact progress gen (fun x => x=R) rfl (Ne.symm ne) .root xs (fun b _ => all b)

def enum : List B → List (B → Prop)
  | [] => [fun _ => False]
  | x::xs => enum xs ++ (enum xs).map (fun p b => p b ∨ b = x)

theorem enum_len (xs : List B) : (enum xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [enum,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem enum_all (xs : List B) (p : B → Prop) (all : ∀ b, p b → b ∈ xs) :
    p ∈ enum xs := by
  induction xs generalizing p with
  | nil =>
    have eq : p = fun _ => False := by
      funext b
      exact propext ⟨fun h => List.not_mem_nil (all b h), False.elim⟩
    rw [eq,enum]
    exact List.mem_cons_self
  | cons x xs ih =>
    rw [enum,List.mem_append]
    by_cases h : p x
    · let q := fun b => p b ∧ b ≠ x
      have qsub : ∀ b, q b → b ∈ xs := by
        intro b hb
        exact (List.mem_cons.mp (all b hb.1)).resolve_left hb.2
      refine .inr (List.mem_map.mpr ⟨q,ih q qsub,?_⟩)
      funext b
      exact propext ⟨fun a => a.elim (fun t => t.1) (fun e => e.symm ▸ h),
                       fun pb => (Classical.em (b=x)).elim Or.inr (fun ne => .inl ⟨pb,ne⟩)⟩
    · refine .inl (ih p ?_)
      intro b hb
      exact (List.mem_cons.mp (all b hb)).resolve_left (fun eq => h (eq ▸ hb))

theorem finite_program (ne : R ≠ T) (xs : List B) (all : ∀ b, b ∈ xs) :
    ∃ (G : Program (B → Prop) B) (states : List (B → Prop)),
     PrefixSI G R ∧ Sound G R T ∧ Complete G R T ∧
     (∀ q, q ∈ states) ∧ states.length = 2^xs.length :=
  ⟨collect R T,enum xs,incremental R T,sound R T,complete ne xs all,
   fun q => enum_all xs q (fun b _ => all b),enum_len xs⟩

inductive Three where | s | x | z
  deriving DecidableEq
open Three

def g : Three → Three → Three
  | s,s => x
  | s,x => z
  | _,_ => s

theorem small_gen : Generates g s z :=
  fun _ K => K.2 s x K.1 (K.2 s s K.1 K.1)

theorem small_hard (L : List Three) (h : SetMark g s 2 L) : z ∉ L := by
  induction h with
  | empty => exact List.not_mem_nil
  | root _ _ _ ih => simp [ih]
  | @fire l a b _ ha hb _ hl ih =>
    have eq : a=b := by
      cases l with
      | nil => contradiction
      | cons u us =>
        have hu : us = [] := List.length_eq_zero_iff.mp (by simp at hl; omega)
        subst us
        simp only [List.mem_singleton] at ha hb
        exact ha.trans hb.symm
    subst b
    cases a <;> simp [g,ih]
  | trim _ sub _ ih => exact fun hz => ih (sub hz)

theorem example_bound {Q : Type} {G : Program Q B}
    (si : PrefixSI G R) (sf : Sound G R T) (cp : Complete G R T)
    (ne : R ≠ T) (states : List Q) (sc : ∀ q, q ∈ states)
    (labels : List B) (nd : labels.Nodup) (rs : R ∉ labels) (ts : T ∉ labels)
    (enough : 3 ≤ labels.length) : 2 ≤ states.length := by
  exact gkm_bound si sf cp ne (show s ≠ z by decide) small_gen
    (l:=1) small_hard states [x] labels sc
      (by intro a; cases a <;> simp) (by decide) nd (by decide) (by decide) rs ts enough
      (by decide)

#print axioms finite_program
#print axioms small_gen
#print axioms small_hard
#print axioms example_bound
end
end Phase6B.Nonvacuity
