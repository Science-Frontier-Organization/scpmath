import Halves

namespace Phase7B.Order
open Uniform Probe Phase6B.Segments Phase6B.Eight Phase6B.Seeds Phase6B.Semantic

variable {I Q : Type} {m n : Nat}

theorem join {G : Graph I Q} {x : I → Bool} {a b c} {t u}
    (v : Reads G x a t b) (w : Reads G x b u c) : Reads G x a (t++u) c := by
  induction v with
  | stop => exact w
  | free e _ ih => exact .free e (ih w)
  | test e _ ih => exact .test e (ih w)

theorem agree {G : Graph I Q} {x y : I → Bool} {a b} {t}
    (v : Reads G x a t b) (h : ∀ i∈t, x i=y i) : Reads G y a t b := by
  induction v with
  | stop => exact .stop _
  | free e _ ih => exact .free e (ih h)
  | @test p q r u i e _ ih =>
    rw [h i (by simp)] at e
    exact .test e (ih (fun j hj => h _ (List.mem_cons_of_mem _ hj)))

def paired (x y : Tape m) : Tape (2*m) := fun i =>
  if h : i.val<m then x ⟨i.val,h⟩ else y ⟨i.val-m,by omega⟩

theorem iff_pair (x y : Tape m) : halves (2*m) (paired x y) ↔ x=y := by
  rw [halves,Nat.mul_div_cancel_left _ (by decide : 0<2),funext_iff]
  apply forall_congr'
  intro i
  have hl : i.val < 2*m := by omega
  have hr : m+i.val < 2*m := by omega
  have e : bits (paired x y) i.val=x i := by simp [bits,hl,paired,i.isLt]
  have w : bits (paired x y) (m+i.val)=y i := by
    simp [bits,hr,paired,Nat.not_lt.mpr (Nat.le_add_right m i.val)]
    exact congrArg y (Fin.ext (by simp; omega))
  rw [e,w]

def Blocks (m : Nat) (s : List (Fin n)) :=
  ∃ l r, s=l++r ∧ (∀ i∈l, i.val<m) ∧ ∀ i∈r, m≤i.val

def Increasing (s : List (Fin n)) := s.Pairwise (fun a b => a.val<b.val)

theorem increasing_blocks (s : List (Fin n)) (m : Nat) (h : Increasing s) : Blocks m s := by
  induction s with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons i s ih =>
    obtain ⟨lt,w⟩ := List.pairwise_cons.mp h
    by_cases a : i.val<m
    · obtain ⟨l,r,rfl,h₁,h₂⟩ := ih w
      exact ⟨i::l,r,rfl,by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | h'
        · exact a
        · exact h₁ _ h', h₂⟩
    · refine ⟨[],i::s,rfl,by simp,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | u
      · exact Nat.le_of_not_lt a
      · have := lt j u; omega

def via (G : Graph (Fin (2*m)) Q) (x : Tape m) (q : Q) : Prop :=
  ∃ l r, Reads G (paired x x) G.start l q ∧ Reads G (paired x x) q r G.finish ∧
     (∀ i∈l, i.val<m) ∧ ∀ i∈r, m≤i.val

theorem via_inj {G : Graph (Fin (2*m)) Q} (ok : Reliable G (halves (2*m)))
    {u v : Tape m} {q} (x : via G u q) (y : via G v q) : u=v := by
  obtain ⟨l,_,a,_,ha,_⟩ := x
  obtain ⟨_,r,_,b,_,hb⟩ := y
  have p : Reads G (paired u v) G.start l q := agree a fun i hi => by simp [paired,ha i hi]
  have w : Reads G (paired u v) q r G.finish :=
    agree b fun i hi => by simp [paired,Nat.not_lt.mpr (hb i hi)]
  exact (iff_pair ..).mp (ok _ _ (to_walk (join p w)))

theorem cut_lower (G : Graph (Fin (2*m)) Q) (ok : Reliable G (halves (2*m)))
    (cover : ∀ x, halves _ x → ∃ t, Reads G x G.start t G.finish ∧ Blocks m t)
    (qs : List Q) (pool : ∀ q, q∈qs) : 2^m ≤ qs.length := by
  classical
  have mid (x : Tape m) : ∃ q, via G x q := by
    obtain ⟨t,a,l,r,e,hl,hr⟩ := cover _ ((iff_pair x x).mpr rfl)
    obtain ⟨q,g,h⟩ := chop a e
    exact ⟨q,l,r,g,h,hl,hr⟩
  let index := fun x => (mid x).choose
  have nd : ((allBits m).map index).Nodup := by
    apply List.pairwise_map.mpr
    apply (bit_nd m).imp
    intro u v ne e
    have x : via G u (index u) := (mid u).choose_spec
    rw [e] at x
    exact ne (via_inj ok x (mid v).choose_spec)
  have bound := list_bound nd (show (allBits m).map index ⊆ qs from fun i _ => pool _)
  rwa [List.length_map, bit_len] at bound

#print axioms cut_lower
end Phase7B.Order
