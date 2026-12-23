import Trace

/- A one-bit validation node and the same graph with that bit frozen. -/
namespace Phase7B
open Classical Phase6B.Frequency Phase6B.Eight Phase6B.Segments Phase6B.Semantic
noncomputable section
variable {I Q : Type}

def skipBit (i : I) (t : List I) := outside [i] t
def firstOnly (i : I) (t : List I) := i :: skipBit i t

theorem skip_out (i : I) (t : List I) : i ∉ skipBit i t := by
  simp [skipBit,outside]

theorem skip_le (i j : I) (t : List I) : hits j (skipBit i t) ≤ hits j t := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons k t ih =>
    by_cases e : k=i
    · rw [show skipBit i (k::t) = skipBit i t by simp [skipBit,outside,e]]
      unfold hits at *
      rw [List.countP_cons]
      omega
    · rw [show skipBit i (k::t) = k::skipBit i t by simp [skipBit,outside,e]]
      unfold hits at *
      rw [List.countP_cons,List.countP_cons]
      omega

theorem remain (i : I) (t : List I) (j : I) (h : j ∈ repeated (firstOnly i t)) :
    j ≠ i ∧ j ∈ repeated t := by
  have a := ((mem_rep j i _).mp h).resolve_right (fun e => skip_out _ _ e.2)
  have e := (twice j _).mp a
  have ne : j ≠ i := by
    rintro rfl
    exact skip_out j t ((positive_hits j (skipBit j t)).mp (by omega))
  exact ⟨ne,(twice ..).mpr (Nat.le_trans e (skip_le ..))⟩

theorem save_bit (i : I) (t : List I) (hi : i ∈ repeated t) :
    cost (firstOnly i t) + 1 ≤ cost t := by
  have nd : (i :: repeated (firstOnly i t)).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (remain i t i h).1 rfl,repeated_nd _⟩
  apply list_bound nd
  intro j hj
  rcases List.mem_cons.mp hj with rfl|h
  · exact hi
  · exact (remain _ _ _ h).2

def cache (G : Graph I Q) (i : I) (b : Bool) : Graph I (Option Q) where
  start := none
  finish := some G.finish
  free := fun u v => match u,v with
    | some p, some q => G.free p q ∨ G.edge p i b q
    | _, _ => False
  edge := fun u j a v => match u,v with
    | none, some q => j=i ∧ a=b ∧ q=G.start
    | some p, some q => j≠i ∧ G.edge p j a q
    | _, _ => False

variable {G : Graph I Q} {i : I} {b : Bool} {x : Word I}

theorem cache_forward {p q : Q} {t}
    (r : Reads G x p t q) (e : x i=b) :
    Reads (cache G i b) x (some p) (skipBit i t) (some q) := by
  induction r with
  | stop => exact .stop _
  | @free p q _ _ h _ ih => exact .free (q:=some q) (Or.inl h) ih
  | @test p q r t j h _ ih =>
    by_cases a : j=i
    · subst j
      rw [show skipBit i (i::t) = skipBit i t by simp [skipBit,outside]]
      rw [e] at h
      exact .free (q:=some q) (Or.inr h) ih
    · rw [show skipBit i (j::t) = j::skipBit i t by simp [skipBit,outside,a]]
      exact .test (q:=some q) ⟨a,h⟩ ih

theorem validated {t} (r : Reads G x G.start t G.finish) :
    Reads (cache G i (x i)) x none (firstOnly i t) (some G.finish) :=
  .test (q:=some G.start) ⟨rfl,rfl,rfl⟩ (cache_forward r rfl)

private theorem body {p q : Option Q} {t}
    (r : Reads (cache G i b) x p t q) (e : x i=b) :
    ∀ a z : Q, p=some a → q=some z → ∃ v, Reads G x a v z := by
  induction r with
  | stop p =>
    intro a z ha hz
    have eq := Option.some.inj (ha.symm.trans hz)
    subst z
    exact ⟨_,.stop _⟩
  | @free p q r t h _ ih =>
    rintro a z rfl hr
    cases q with
    | none => exact False.elim h
    | some y =>
      obtain ⟨v,w⟩ := ih y z rfl hr
      change G.free a y ∨ G.edge a i b y at h
      rcases h with hf|ht
      · exact ⟨_,.free hf w⟩
      · rw [←e] at ht
        exact ⟨_,.test ht w⟩
  | @test p q r t j h _ ih =>
    rintro a z rfl hr
    cases q with
    | none => exact False.elim h
    | some y =>
      obtain ⟨v,w⟩ := ih y z rfl hr
      change j≠i ∧ G.edge a j (x j) y at h
      exact ⟨_,.test h.2 w⟩

theorem cache_back {t} (r : Reads (cache G i b) x none t (some G.finish)) :
    x i=b ∧ ∃ v, Reads G x G.start v G.finish := by
  cases r with
  | free h _ =>
    rename_i q
    cases q <;> exact False.elim h
  | test h w =>
    rename_i q t j
    cases q with
    | none => exact False.elim h
    | some a =>
      change j=i ∧ x j=b ∧ a=G.start at h
      rcases h with ⟨rfl,e,rfl⟩
      exact ⟨e,body w e _ _ rfl rfl⟩

theorem cache_sound {F : Word I → Prop} (h : Reliable G F) :
    Reliable (cache G i b) F := by
  rw [reliable_iff]
  intro x t r
  exact (reliable_iff G F).mp h x _ (cache_back r).2.choose_spec

def liftPool (qs : List Q) : List (Option Q) := none :: qs.map some
theorem pool_len (qs : List Q) : (liftPool qs).length = qs.length+1 := by simp [liftPool]
theorem pool_mem {qs : List Q} (h : ∀ q, q∈qs) (a : Option Q) : a∈liftPool qs := by
  cases a <;> simp [liftPool,h]

#print axioms validated
#print axioms cache_back
#print axioms cache_sound
end
end Phase7B
