import FirstBatch.III.Adjacent
import FirstBatch.III.Cost

/-! # Adjacent data as observations of unrestricted full path laws

Consistency of the reported overlaps suffices for an unrestricted completion.
The count linear program has an attained minimum, equal to the best value of
ρ among all such completions. -/

noncomputable section
open Finset
namespace FirstBatch.III.Adjacent
open Local

variable {n : ℕ}

def meansOf (p : Law (Word (n+1))) : Profile n := fun i => p.mean fun x => bitMass (x i)

def changesOf (p : Law (Word (n+1))) : Changes n :=
  fun j => p.mean fun x => bitMass (x j.castSucc + x j.succ)

def observe (p q : Law (Word (n+1))) : Tables n :=
  ⟨meansOf p,meansOf q,changesOf p,changesOf q⟩

theorem from_coupling {p q : Law (Word (n+1))} {u} (hu : Coupling p q u) :
    report (u.map (paths n).symm) = observe p q := by
  rw [← hu.1,← hu.2]
  unfold observe meansOf changesOf
  simp only [report,stage,edge,means,Law.mean_map,
    read_zero,read_one,paths,Equiv.coe_fn_symm_mk,Prod.fst_add,Prod.snd_add]

theorem to_coupling (w : Law (States n)) :
    observe ((w.map (paths n)).map Prod.fst) ((w.map (paths n)).map Prod.snd) = report w := by
  have h := from_coupling (u := w.map (paths n)) ⟨rfl,rfl⟩
  rw [Law.map_map,show (fun s => (paths n).symm (paths n s)) = id from rfl,Law.map_id] at h
  exact h.symm

theorem observe_consistent (p q : Law (Word (n+1))) : Consistent (observe p q) := by
  rw [← from_coupling (show Coupling p q (p.prod q) by simp [Coupling])]
  exact report_consistent _

theorem bit_mean_injective : Function.Injective (fun u : Law Bit => u.mean bitMass) := by
  intro u v h
  have hu := u.total
  have hv := v.total
  rw [bit_sum] at hu hv
  simp [Law.mean,bit_sum,bitMass] at h
  ext b
  rcases bit_cases b with rfl | rfl <;> linarith

theorem arm_completion (p : Profile n) (a : Changes n)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ j, a j ∈ interval (p j.castSucc) (p j.succ)) :
    ∃ q : Law (Word (n+1)), meansOf q = p ∧ changesOf q = a := by
  let b := fun i => (Law.point (0 : Bit)).mix (Law.point 1) ⟨p i,hp i⟩
  have hb (i) : (b i).mean bitMass = p i := by simp [b,Law.mean_mix,bitMass]
  choose e he using fun j => (disagreement ..).mpr (ha j)
  have h (j) : (e j).map Prod.fst = b j.castSucc ∧ (e j).map Prod.snd = b j.succ := by
    constructor
    · apply bit_mean_injective
      simp only [hb,Law.mean_map]
      exact congrFun (he j) 0
    · apply bit_mean_injective
      simp only [hb,Law.mean_map]
      exact congrFun (he j) 1
  obtain ⟨q,hq,hq'⟩ := glue_chain n b e h
  refine ⟨q,funext fun i => ?_,funext fun j => ?_⟩
  · rw [← hb i,← hq,Law.mean_map]
    rfl
  · have hx := congrFun (he j) 2
    rw [← hq',means,Law.mean_map] at hx
    exact hx

theorem completion_iff (H : Tables n) :
    (∃ p q, observe p q = H) ↔ Consistent H := by
  constructor
  · rintro ⟨p,q,rfl⟩
    exact observe_consistent p q
  · intro hc
    obtain ⟨p,hp,hp'⟩ := arm_completion H.p₀ H.a₀ (fun i => (hc.1 i).1) (fun j => (hc.2 j).1)
    obtain ⟨q,hq,hq'⟩ := arm_completion H.p₁ H.a₁ (fun i => (hc.1 i).2) (fun j => (hc.2 j).2)
    exact ⟨p,q,by rw [observe,hp,hp',hq,hq']⟩

theorem compact_completions (H : Tables n) : IsCompact {w | report w = H} := by
  have hstage (k) : Continuous (fun w : Law (States n) => fun i => stage w i k) := by
    apply continuous_pi
    intro i
    simp only [stage,means,Law.mean_map]
    exact Law.continuous_mean _
  have hedge (k) : Continuous (fun w : Law (States n) => fun j => edge w j k) := by
    apply continuous_pi
    intro j
    simp only [edge,means,Law.mean_map]
    exact Law.continuous_mean _
  obtain ⟨p₀,p₁,a₀,a₁⟩ := H
  simp only [report,Tables.mk.injEq,Set.setOf_and]
  exact ((isClosed_eq (hstage 0) continuous_const).inter
    ((isClosed_eq (hstage 1) continuous_const).inter
    ((isClosed_eq (hedge 0) continuous_const).inter
    (isClosed_eq (hedge 1) continuous_const)))).isCompact

theorem least_linear_program {H : Tables n} (hc : Consistent H) :
    ∃ v, IsLeast {v : ℝ | ∃ φ ω, admissible H φ ω ∧ objective φ ω = v} v ∧
      IsLeast {v : ℝ | ∃ p q, observe p q = H ∧ ρ p q = v} v := by
  rw [← count_range hc]
  obtain ⟨p,q,hpq⟩ := (completion_iff H).mpr hc
  have hne : {w | report w = H}.Nonempty :=
    ⟨_,(from_coupling (show Coupling p q (p.prod q) by simp [Coupling])).trans hpq⟩
  obtain ⟨w,hw,hm⟩ := (compact_completions H).exists_isMinOn hne
    (Law.continuous_mean (fun s => (count s : ℝ))).continuousOn
  have hlo (p q) (h : observe p q = H) : w.mean (fun s => (count s : ℝ)) ≤ ρ p q := by
    obtain ⟨u,hu,he,_⟩ := optimal Cost.count.fare p q
    have h₁ : w.mean (fun s => (count s : ℝ)) ≤ (u.map (paths n).symm).mean
        (fun s => (count s : ℝ)) :=
      hm (show report (u.map (paths n).symm) = H from (from_coupling hu).trans h)
    rw [Law.mean_map] at h₁
    exact h₁.trans_eq he
  let u := w.map (paths n)
  let p' := u.map Prod.fst
  let q' := u.map Prod.snd
  have h' : observe p' q' = H := (to_coupling w).trans hw
  have he : ρ p' q' = w.mean (fun s => (count s : ℝ)) := by
    refine le_antisymm ?_ (hlo p' q' h')
    have h := transport_le Cost.count.fare (show Coupling p' q' u from ⟨rfl,rfl⟩)
    unfold u at h
    rw [Law.mean_map] at h
    exact h
  refine ⟨_,⟨⟨w,hw,rfl⟩,?_⟩,⟨⟨p',q',h',he⟩,?_⟩⟩
  · rintro _ ⟨w',hw',rfl⟩
    exact hm hw'
  · rintro _ ⟨p,q,h,rfl⟩
    exact hlo p q h

end FirstBatch.III.Adjacent
