import FirstBatch.II.IllustrationPaths
import FirstBatch.II.IllustrationCut

/-!
# Figure 1: the two bold routes through three arbitrary children

Both routes are paths of the same charts used by the automata. The tests
below characterize their answers on every coloring, including colorings
with disagreements on a skipped component.
-/

namespace FirstBatch.II.Illustration

variable (A : Pattern) (i j l : A.I)

def three : Blocks A.I := .cons i (.cons j (.last l))

abbrev top := (A.L.F (three A i j l)).net
abbrev bottom := (A.R.F (three A i j l)).net

/-- The second head and one path through each child. -/
def upperPath (p : (A.F i).net.Path) (q : (A.F j).net.Path) (r : (A.F l).net.Path) :
    (top A i j l).Path :=
  (Sum.inr (Sum.inl (0 : Fin 1)),p,q,r)

/-- The second child and one edge in each new bundle. -/
def lowerPath (q : (A.F j).net.Path)
    (u : Fin (A.width i)) (v : Fin (A.width j)) (w : Fin (A.width l)) :
    (bottom A i j l).Path :=
  (Sum.inr (Sum.inl q),u,v,w)

open Sum

theorem upper_iff (p : (A.F i).net.Path) (q : (A.F j).net.Path) (r : (A.F l).net.Path)
    (c : (top A i j l).Paint) (b : Bool) :
    (top A i j l).Mono c (upperPath A i j l p q r) b ↔
      c (inl (inr (inl (0 : Fin 1)))) = b ∧
      (A.F i).net.Mono (fun e => c (inr (inl e))) p b ∧
      (A.F j).net.Mono (fun e => c (inr (inr (inl e)))) q b ∧
      (A.F l).net.Mono (fun e => c (inr (inr (inr e)))) r b := by
  constructor
  · intro h
    exact ⟨h _ rfl,fun e => h (inr (inl e)),fun e => h (inr (inr (inl e))),
      fun e => h (inr (inr (inr e)))⟩
  · rintro ⟨ha,hp,hq,hr⟩ e he
    change (Fin 1 ⊕ Fin 1 ⊕ Fin 1) ⊕
      (A.F i).net.Edge ⊕ (A.F j).net.Edge ⊕ (A.F l).net.Edge at e
    rcases e with (e | e | e) | e | e | e
    · exact False.elim he
    · rw [Subsingleton.elim e (0 : Fin 1)]
      exact ha
    · exact False.elim he
    · exact hp e he
    · exact hq e he
    · exact hr e he

theorem lower_iff (q : (A.F j).net.Path)
    (u : Fin (A.width i)) (v : Fin (A.width j)) (w : Fin (A.width l))
    (c : (bottom A i j l).Paint) (b : Bool) :
    (bottom A i j l).Mono c (lowerPath A i j l q u v w) b ↔
      (A.F j).net.Mono (fun e => c (inl (inr (inl e)))) q b ∧
      c (inr (inl u)) = b ∧ c (inr (inr (inl v))) = b ∧ c (inr (inr (inr w))) = b := by
  constructor
  · intro h
    exact ⟨fun e => h (inl (inr (inl e))),h _ rfl,h _ rfl,h _ rfl⟩
  · rintro ⟨hq,hu,hv,hw⟩ e he
    change ((A.F i).net.Edge ⊕ (A.F j).net.Edge ⊕ (A.F l).net.Edge) ⊕
      Fin (A.width i) ⊕ Fin (A.width j) ⊕ Fin (A.width l) at e
    rcases e with (e | e | e) | e | e | e
    · exact False.elim he
    · exact hq e he
    · exact False.elim he
    · change u = e at he
      exact he ▸ hu
    · change v = e at he
      exact he ▸ hv
    · change w = e at he
      exact he ▸ hw

/-- Even with the associated mark word fixed before the coloring, the chart
checks exactly the indicated route and no other edges. -/
theorem represented (C : Pattern) (s : C.I) (p : (C.F s).net.Path) :
    ∃ y : Word C.Y (C.width s), (C.F s).trace y.val p ∧
      ∀ c : (C.F s).net.Paint, ∃ x : Word C.X (C.width s), (C.F s).paint x.val = c ∧
        ∀ b, C.task (C.width s) x y b ↔ (C.F s).net.Mono c p b := by
  obtain ⟨y,hy,ht⟩ := (C.F s).ontoR p
  refine ⟨⟨y,(C.F s).lenR y hy⟩,ht,fun c => ?_⟩
  obtain ⟨x,hx,hc⟩ := (C.F s).ontoL c
  refine ⟨⟨x,(C.F s).lenL x hx⟩,hc,fun b => ?_⟩
  constructor
  · rintro ⟨s',h⟩
    cases C.sep.1 s s' x hx h.1.1
    obtain ⟨p',hp',hm⟩ := h.2
    cases (C.F s).unique y p p' ht hp'
    exact hc ▸ hm
  · intro hm
    exact ⟨s,⟨hx,hy⟩,p,ht,hc.symm ▸ hm⟩

theorem figure_one (p : (A.F i).net.Path) (q : (A.F j).net.Path) (r : (A.F l).net.Path)
    (u : Fin (A.width i)) (v : Fin (A.width j)) (w : Fin (A.width l)) :
    let s := three A i j l
    (∃ y : Word A.L.Y (A.L.width s), (A.L.F s).trace y.val (upperPath A i j l p q r) ∧
      ∀ c : (top A i j l).Paint, ∃ x : Word A.L.X (A.L.width s), (A.L.F s).paint x.val = c ∧
        ∀ b, A.L.task (A.L.width s) x y b ↔
          c (inl (inr (inl (0 : Fin 1)))) = b ∧
          (A.F i).net.Mono (fun e => c (inr (inl e))) p b ∧
          (A.F j).net.Mono (fun e => c (inr (inr (inl e)))) q b ∧
          (A.F l).net.Mono (fun e => c (inr (inr (inr e)))) r b) ∧
    (∃ y : Word A.R.Y (A.R.width s), (A.R.F s).trace y.val (lowerPath A i j l q u v w) ∧
      ∀ c : (bottom A i j l).Paint, ∃ x : Word A.R.X (A.R.width s), (A.R.F s).paint x.val = c ∧
        ∀ b, A.R.task (A.R.width s) x y b ↔
          (A.F j).net.Mono (fun e => c (inl (inr (inl e)))) q b ∧
          c (inr (inl u)) = b ∧ c (inr (inr (inl v))) = b ∧ c (inr (inr (inr w))) = b) := by
  intro s
  constructor
  · obtain ⟨y,h,g⟩ := represented A.L s (upperPath A i j l p q r)
    refine ⟨y,h,fun c => ?_⟩
    obtain ⟨x,hx,e⟩ := g c
    exact ⟨x,hx,fun b => (e b).trans (upper_iff A i j l p q r c b)⟩
  · obtain ⟨y,h,g⟩ := represented A.R s (lowerPath A i j l q u v w)
    refine ⟨y,h,fun c => ?_⟩
    obtain ⟨x,hx,e⟩ := g c
    exact ⟨x,hx,fun b => (e b).trans (lower_iff A i j l q u v w c b)⟩

end FirstBatch.II.Illustration
