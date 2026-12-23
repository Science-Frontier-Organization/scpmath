import Assembly

/- From the explicit chain of Assembly to the lower bound on every
sufficiently large universe. All logarithms below are integer logarithms. -/
namespace Phase6B.AssemblyRate
open Classical Phase6B.Semantic Phase6B.Visits Phase6B.LocalPrice
     Phase6B.Packing Phase6B.History Phase6B.Optimum Phase6B.Assembly
noncomputable section
set_option maxHeartbeats 1000000

def cost (F d : Nat) := F*(d+1)*2^d
def factor (C : Nat) := C+2^(64*C)*C+4*2^(64*C)

theorem funding {C h d : Nat} (big : cost (factor C) d ≤ h) :
    cost C d ≤ h ∧
    2^(64*C)*cost C d ≤ h-cost C d ∧
    4*2^(64*C)*(d+1)*2^d ≤ h-cost C d := by
  simp only [cost,factor,Nat.add_mul,Nat.mul_assoc] at *
  omega

theorem cost_len (d : Nat) :
    (allNames (allot d)).length = cost budgetC d := by
  rw [allNames,chunk_size,allocation,cost]
  simp only [budgetC,← Nat.mul_assoc]

theorem step_min {F : Nat} (pos : 0 < F) (d : Nat) : 2^d ≤ cost F d :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos pos (Nat.succ_pos d))

theorem factor_pos {C : Nat} (pos : 0 < C) : 0 < factor C := by
  unfold factor
  omega

variable {Q B : Type} {G : Program Q B} {R T : B}

theorem finite_bound {C d : Nat} (cc : budgetC = C)
    (ok : PrefixSI G R) (sf : Sound G R T) (cp : Complete G R T)
    (ne : R ≠ T) (states : List Q) (labels : List B)
    (sc : ∀ q, q ∈ states) (nl : labels.Nodup)
    (rs : R ∉ labels) (ts : T ∉ labels)
    (big : cost (factor C) d ≤ labels.length) :
    (d+1)^(2^d) ≤ states.length := by
  obtain ⟨f,frame⟩ := assembly d
  obtain ⟨en,ro,ga⟩ := funding big
  have len := cost_len d
  have pc : 0 < budgetC := by decide
  have hb := step_min pc d
  rw [← len] at hb
  rw [cc] at frame pc len
  rw [← len] at en ro ga
  refine optimal (C:=C) (K:=d+1) ((compatible_iff G R).mpr ok) sf cp ne (flag _)
    (generated _ f) states _ labels sc (fun _ hs hz => nonzero hs hz)
    (chunk_nd (a:=0) (w:=allot d) (N:=allot d) (by omega)) nl ?_ ?_ rs ts
    frame pc hb en ro ga
  · intro h
    have v := ((names _).mp h).1
    rw [lo] at v
    omega
  · intro h
    have v := ((names _).mp h).2
    rw [hi] at v
    omega

#print axioms finite_bound

variable {F h d S : Nat}

theorem step_mono {a b : Nat} (ab : a ≤ b) : cost F a ≤ cost F b :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ ab))
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr ab)

theorem first_crossing {k : Nat} (base : cost F k ≤ h) {b : Nat}
    (high : h < cost F b) :
    ∃ d, k ≤ d ∧ cost F d ≤ h ∧ h < cost F (d+1) := by
  induction b with
  | zero =>
    have := step_mono (F:=F) (Nat.zero_le k)
    omega
  | succ b ih =>
    by_cases lo : cost F b ≤ h
    · exact ⟨b,by
        apply Classical.byContradiction
        intro bad
        have := step_mono (F:=F) (show b+1 ≤ k by omega)
        omega,lo,high⟩
    · exact ih (by omega)

theorem select (pos : 0 < F) (base : cost F (F.log2+1) ≤ h) :
    ∃ d, 1 ≤ d ∧ F ≤ 2^d ∧ cost F d ≤ h ∧ h < cost F (d+1) := by
  obtain ⟨d,gt,lo,hi⟩ :=
    first_crossing base (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (step_min pos h))
  exact ⟨d,by omega, Nat.le_of_lt ((Nat.log2_lt (Nat.ne_of_gt pos)).mp gt),lo,hi⟩

theorem height_bounds (pos : 0 < F) (ff : F ≤ 2^d)
    (lo : cost F d ≤ h) (hi : h < cost F (d+1)) :
    d ≤ h.log2 ∧ h.log2 < 3*(d+1) := by
  have low := Nat.le_trans (step_min pos d) lo
  have hp : h ≠ 0 := by
    have := Nat.pow_pos (by decide : 0 < 2) (n:=d)
    omega
  refine ⟨(Nat.le_log2 hp).mpr low,(Nat.log2_lt hp).mpr ?_⟩
  have small : d+1+1 ≤ 2^(d+1) := Nat.lt_two_pow_self
  have ff' := Nat.le_trans ff ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr
    (show d ≤ d+1 by omega))
  apply Nat.lt_of_lt_of_le hi
  have cap := Nat.mul_le_mul_right (2^(d+1)) (Nat.mul_le_mul ff' small)
  rw [← Nat.pow_add,← Nat.pow_add,
    show d+1+(d+1)+(d+1) = 3*(d+1) by omega] at cap
  exact cap

theorem log_ratio (one : 1 ≤ d) (low : d ≤ h.log2) (high : h.log2 < 3*(d+1)) :
    h.log2.log2 ≤ 3*(d+1).log2 := by
  have pl : 1 ≤ (d+1).log2 :=
    (Nat.le_log2 (show d+1 ≠ 0 by omega)).mpr (by simp; omega)
  have hm : d+1 < 2^((d+1).log2+1) :=
    (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have v : h.log2 < 2^((d+1).log2+1+2) := by
    rw [Nat.pow_add 2 ((d+1).log2+1) 2]
    omega
  have := (Nat.log2_lt (show h.log2 ≠ 0 by omega)).mpr v
  omega

theorem state_log (lb : (d+1)^(2^d) ≤ S) :
    (d+1).log2*2^d ≤ S.log2 := by
  have hp : S ≠ 0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.succ_pos d)) lb)
  apply (Nat.le_log2 hp).mpr
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.log2_self_le (Nat.succ_ne_zero d)) _) lb

theorem envelope (pos : 0 < F) (one : 1 ≤ d) (ff : F ≤ 2^d)
    (lo : cost F d ≤ h) (hi : h < cost F (d+1))
    (lb : (d+1)^(2^d) ≤ S) :
    h * h.log2.log2 ≤ 12*F*(h.log2+1)*S.log2 := by
  obtain ⟨u,v⟩ := height_bounds pos ff lo hi
  have enough : h ≤ 4*F*(h.log2+1)*2^d := by
    apply Nat.le_trans (Nat.le_of_lt hi)
    unfold cost
    rw [Nat.pow_succ]
    calc
      _ ≤ F*(2*(h.log2+1))*(2^d*2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by rw [show (4:Nat)=2*2 by decide]; ac_rfl
  calc
    _ ≤ 4*F*(h.log2+1)*2^d*(3*(d+1).log2) := Nat.mul_le_mul enough (log_ratio one u v)
    _ = 12*F*(h.log2+1)*((d+1).log2*2^d) := by
        rw [show (12:Nat)=4*3 by decide]
        ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (state_log lb)

theorem all_lengths {F : Nat} (eqF : factor budgetC = F)
    (ok : PrefixSI G R) (sf : Sound G R T) (cp : Complete G R T)
    (ne : R ≠ T) (states : List Q) (labels : List B)
    (sc : ∀ q, q ∈ states) (nl : labels.Nodup)
    (rs : R ∉ labels) (ts : T ∉ labels)
    (big : cost F (F.log2+1) ≤ labels.length) :
    labels.length * labels.length.log2.log2 ≤
      12*F*(labels.length.log2+1)*states.length.log2 := by
  have pos := factor_pos (show 0 < budgetC by decide)
  rw [eqF] at pos
  obtain ⟨d,one,ff,lo,hi⟩ := select pos big
  apply envelope pos one ff lo hi
  rw [← eqF] at lo
  exact finite_bound rfl ok sf cp ne states labels sc nl rs ts lo

#print axioms envelope
#print axioms all_lengths

/- Finite enumeration facts are repeated here to keep the A and C
dossiers independent. -/
theorem nd (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h e
  rw [List.getElem_finRange,List.getElem_finRange] at e
  exact (Nat.ne_of_lt h) (congrArg Fin.val e)

theorem mem {n : Nat} (x : Fin n) : x ∈ List.finRange n := by
  refine List.mem_iff_getElem.mpr ⟨x.val,by simp,?_⟩
  rw [List.getElem_finRange]
  rfl

theorem log_mono {a b : Nat} (pa : 0 < a) (le : a ≤ b) :
    a.log2 ≤ b.log2 :=
  (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) le)

theorem log_double {a b : Nat} (pa : 0 < a) (pb : 0 < b) (le : b ≤ 2*a) :
    b.log2 ≤ a.log2+1 := by
  have ha : a < 2^(a.log2+1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt (by omega)).mpr
  rw [Nat.pow_succ _ (a.log2+1)]
  omega

theorem restore {n : Nat} (base : 4 ≤ h) (e : h+2 = n)
    (bound : h * h.log2.log2 ≤ 12*F*(h.log2+1)*S.log2) :
    n*n.log2.log2 ≤ 96*F*n.log2*S.log2 := by
  have one : 2 ≤ h.log2 := (Nat.le_log2 (by omega)).mpr base
  have two : 1 ≤ h.log2.log2 := (Nat.le_log2 (by omega)).mpr one
  have three := log_mono (show 0 < h by omega) (show h ≤ n by omega)
  have four := log_double (show 0 < h by omega) (show 0 < n by omega) (by omega)
  have five := log_double (show 0 < h.log2 by omega) (show 0 < n.log2 by omega) (by omega)
  calc
    _ ≤ 2*h*(2*h.log2.log2) := Nat.mul_le_mul (by omega) (by omega)
    _ = 4*(h*h.log2.log2) := by rw [show (4:Nat)=2*2 by decide]; ac_rfl
    _ ≤ 4*(12*F*(h.log2+1)*S.log2) := Nat.mul_le_mul_left _ bound
    _ ≤ 4*(12*F*(2*n.log2)*S.log2) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by rw [show (96:Nat)=4*12*2 by decide]; ac_rfl

theorem finite_universe {n : Nat} {A : Program (Fin S) (Fin n)} {r t : Fin n}
    (eqF : factor budgetC = F) (big : cost F (F.log2+1)+6 ≤ n)
    (ok : PrefixSI A r) (sf : Sound A r t) (cp : Complete A r t) (ne : r ≠ t) :
    n*n.log2.log2 ≤ 96*F*n.log2*S.log2 := by
  let L := ((List.finRange n).erase r).erase t
  have len : L.length = n-2 := by
    simp only [L,List.length_erase_of_mem ((List.mem_erase_of_ne ne.symm).mpr (mem t)),
      List.length_erase_of_mem (mem r),List.length_finRange]
    omega
  have nr : r ∉ L :=
    fun hr => (nd n).not_mem_erase (List.mem_of_mem_erase hr)
  have nt : t ∉ L := ((nd n).erase r).not_mem_erase
  have bd := all_lengths eqF ok sf cp ne (List.finRange S) L mem
    (((nd n).erase r).erase t) nr nt (by omega)
  rw [List.length_finRange] at bd
  exact restore (by omega : 4 ≤ L.length) (by omega) bd

theorem gen_lower :
    ∃ K n₀ : Nat, 0 < K ∧ ∀ {n S : Nat}, n₀ ≤ n →
      ∀ (A : Program (Fin S) (Fin n)) (r t : Fin n),
        PrefixSI A r → Sound A r t → Complete A r t → r ≠ t →
          n*n.log2.log2 ≤ K*n.log2*S.log2 := by
  generalize eqF : factor budgetC = F
  have pf := factor_pos (show 0 < budgetC by decide)
  rw [eqF] at pf
  exact ⟨96*F,cost F (F.log2+1)+6,Nat.mul_pos (by decide) pf,
    fun {_ _} big _ _ _ => finite_universe eqF big⟩

#print axioms finite_universe
#print axioms gen_lower

end
end Phase6B.AssemblyRate
