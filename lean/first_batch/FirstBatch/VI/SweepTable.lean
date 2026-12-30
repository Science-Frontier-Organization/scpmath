import FirstBatch.VI.SweepSites
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Basic

namespace FirstBatch.VI.Sweep
open Phase7B Phase7B.Uniform Phase7B.Probe Phase7B.TapeMachine
open Phase6B.Shift

/-! A literal finite rule list for the unmodified archival tape machine. -/

open Classical
noncomputable section

variable {σ : Type} {a : Cmd σ}

structure Labels (a : Cmd σ) (start : σ) where
  size : ℕ
  tag : σ → List (Cmd σ) → Fin (size+1)
  first : tag start [a] = 0
  inj : ∀ {s z l k}, l ∈ PCs a → k ∈ PCs a → tag s l = tag z k → s = z ∧ l = k

def labels [Finite σ] (a : Cmd σ) (s : σ) : Labels a s := by
  letI : Fintype (PCs a) := (finitePC a).fintype
  letI := Fintype.ofFinite σ
  let u : σ × (PCs a) := (s,⟨[a],entry a⟩)
  let N := Fintype.card (σ × (PCs a))
  have p : 0 < N := Fintype.card_pos_iff.mpr ⟨u⟩
  let e : σ × (PCs a) ≃ Fin (N-1+1) := Fintype.equivFinOfCardEq (by change N = _; omega)
  let f := e.trans (Equiv.swap (e u) 0)
  refine ⟨N-1,fun z k => if h : k ∈ PCs a then f (z,⟨k,h⟩) else 0,?_,?_⟩
  · simp only [dif_pos (entry a)]
    exact Equiv.swap_apply_left _ _
  · intro z y l k hl hk
    simp only [dif_pos hl,dif_pos hk]
    intro h
    have b := Prod.mk.inj (f.injective h)
    exact ⟨b.1,congrArg Subtype.val b.2⟩

private theorem view_finite : Finite View := by
  let f (v : View) := (v.work,v.address,v.lengthBit,v.left,v.right)
  exact Finite.of_injective f (fun v w => by cases v; cases w; simp [f])

private theorem motion_finite : Finite Motion := by
  let f : Motion → Bool × Bool
    | .stay => (false,false)
    | .left => (true,false)
    | .right => (false,true)
  exact Finite.of_injective f (fun v w => by cases v <;> cases w <;> simp [f])

private theorem rule_finite (c : ℕ) : Finite (Rule c) := by
  letI := view_finite
  letI := motion_finite
  letI := Fintype.ofFinite View
  letI := Fintype.ofFinite Motion
  let f (r : Rule c) := (r.source,r.see,r.answer,r.dest,r.writeWork,r.writeAddress,r.move)
  exact Finite.of_injective f (fun v w => by cases v; cases w; simp [f])

variable {start : σ} (L : Labels a start) (d : ℕ)

def rule (s : σ) (l : List (Cmd σ)) (v : View) (ans : Option Bool)
    (z : σ) (k : List (Cmd σ)) (e : Edit) : Rule L.size :=
  ⟨L.tag s l,v,ans,L.tag z k,e.work,e.addr,e.motion⟩

def legal (r : Rule L.size) : Prop :=
  ∃ s l v ans z k e, l ∈ PCs a ∧ Next s v l ans z k e ∧ rule L s l v ans z k e = r

def table : Machine := by
  letI := rule_finite L.size
  letI := Fintype.ofFinite (Rule L.size)
  exact ⟨L.size,d,(Finset.univ.filter (legal L)).toList,
    (Finset.univ.filter (fun q => ∃ s, L.tag s [] = q)).toList⟩

theorem present (r : Rule L.size) : r ∈ (table L d).rules ↔ legal L r := by
  simp [table]

theorem final (q : Fin (L.size+1)) :
    q ∈ (table L d).accepting ↔ ∃ s, L.tag s [] = q := by
  simp [table]

def Deterministic (T : Machine) : Prop :=
  ∀ r ∈ T.rules, ∀ t ∈ T.rules, r.source = t.source → r.see = t.see →
    r.answer.isSome = t.answer.isSome ∧ (r.answer = t.answer → r = t)

theorem table_det (h : a.det = true) : Deterministic (table L d) := by
  intro r hr t ht
  obtain ⟨s,l,v,i,z,k,e,m,b,rfl⟩ := (present L d _).mp hr
  obtain ⟨s',l',v',i',z',k',e',m',b',rfl⟩ := (present L d _).mp ht
  change L.tag s l = L.tag s' l' → v = v' → _
  intro eq ev
  obtain ⟨rfl,rfl⟩ := L.inj m m' eq
  subst v'
  obtain ⟨j,g⟩ := next_det h m b b'
  refine ⟨j,?_⟩
  change i = i' → _
  intro hi
  obtain ⟨rfl,rfl,rfl⟩ := g hi
  subst i'
  rfl

#print axioms table_det
end
end FirstBatch.VI.Sweep
