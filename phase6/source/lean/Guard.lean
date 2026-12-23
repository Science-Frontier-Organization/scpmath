import Std

/- A binary gate encoding of logical constant tables. The only cells that depend
   on the input are the address-one entries of unary data gates. All other cells,
   including cells never reached by correct evaluation, have fixed answers. -/
namespace Phase6B.Guard
open Classical
noncomputable section

variable {V : Type}

def patterns : List V → List (List V)
  | [] => [[]]
  | u::us => patterns us ++ (patterns us).map (u :: ·)

theorem pattern_count (us : List V) : (patterns us).length = 2^us.length := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [patterns,List.length_append,List.length_map,List.length_cons,Nat.pow_succ,ih]
    omega

def Agrees (f : V → Bool) (s us : List V) :=
  ∀ y ∈ us, decide (y ∈ s) = f y

theorem pattern_exists (us : List V) (f : V → Bool) :
    ∃ s ∈ patterns us, Agrees f s us := by
  induction us with
  | nil => exact ⟨[],List.mem_cons_self,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons u us ih =>
    obtain ⟨s,mem,ok⟩ := ih
    cases hu : f u with
    | false =>
      by_cases h : u ∈ s
      · have sub : ∀ t ∈ patterns us, t ⊆ us := by
          clear ok mem
          induction us with
          | nil => simp [patterns]
          | cons a l il =>
            intro t ht
            rw [patterns,List.mem_append] at ht
            rcases ht with h1|h2
            · exact fun _ m => List.mem_cons_of_mem _ (il _ h1 m)
            obtain ⟨t',m,rfl⟩ := List.mem_map.mp h2
            exact List.cons_subset_cons _ (il _ m)
        have ans := ok u (sub _ mem h)
        simp [h,hu] at ans
      refine ⟨s,List.mem_append.mpr (.inl mem),?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with e|m
      · subst y
        simp [h,hu]
      exact ok y m
    | true =>
      refine ⟨u::s,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨s,mem,rfl⟩)),?_⟩
      intro y hy
      by_cases eq : y=u
      · subst y
        simp [hu]
      have := ok y ((List.mem_cons.mp hy).resolve_left eq)
      simpa [eq] using this

inductive Gate (V : Type)
  | test (v : V) (s : List V) (j : Nat)
  | data (v : V) (s : List V)
  | total (v : V) (j : Nat)

variable (P : V → List V)

def output (v : V) : Gate V := .total v (patterns (P v)).length

def Valid : Gate V → Prop
  | .test v s j => s ∈ patterns (P v) ∧ j ≤ (P v).length
  | .data v s => s ∈ patterns (P v)
  | .total v j => j ≤ (patterns (P v)).length

def kids : Gate V → List (Gate V)
  | .test _ _ 0 => []
  | .test v s (i+1) => [.test v s i,output P ((P v).getD i v)]
  | .data v s => [.test v s (P v).length]
  | .total _ 0 => []
  | .total v (i+1) => [.total v i,.data v ((patterns (P v)).getD i [])]

def table (flag : Bool) (a : Gate V → Bool) : Gate V → Bool
  | .test _ _ 0 => true
  | .test v s (i+1) =>
      let y := (P v).getD i v
      a (.test v s i) && decide (a (output P y) = decide (y ∈ s))
  | .data v s => a (.test v s (P v).length) && flag
  | .total _ 0 => false
  | .total v (i+1) => a (.total v i) || a (.data v ((patterns (P v)).getD i []))

def read (f : V → Bool) (a : Gate V → Bool) (x : Gate V) : Bool :=
  table P (match x with | .data v _ => f v | _ => false) a x

def val (f : V → Bool) : Gate V → Bool
  | .test v s i => decide (Agrees f s ((P v).take i))
  | .data v s => decide (Agrees f s (P v)) && f v
  | .total v i => decide (∃ s ∈ (patterns (P v)).take i, Agrees f s (P v)) && f v

theorem out (f : V → Bool) (v : V) : val P f (output P v)=f v := by
  simp [output,val,pattern_exists (P v) f]

theorem indegree (x : Gate V) : (kids P x).length ≤ 2 := by
  cases x with
  | test v s j => cases j <;> simp [kids]
  | total v j => cases j <;> simp [kids]
  | data v s => simp [kids]

theorem step_take {i : Nat} {L : List V} (h : i < L.length) (d : V) :
    L.take (i+1) = L.take i ++ [L.getD i d] := by
  rw [List.take_add_one]
  simp [List.getD,List.getElem?_eq_getElem h]

theorem evaluates (f : V → Bool) (x : Gate V) (valid : Valid P x) :
    read P f (val P f) x = val P f x := by
  cases x with
  | test v s i =>
    cases i with
    | zero => simp [read,table,val,Agrees]
    | succ i =>
      have hi : i < (P v).length := valid.2
      simp only [read,table,out]
      simp only [val,step_take hi v]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨old,e⟩ y hy
        rcases List.mem_append.mp hy with h|h
        · exact old y h
        rw [List.mem_singleton.mp h]
        exact e.symm
      · intro h
        exact ⟨fun y hy => h y (List.mem_append.mpr (.inl hy)),
               (h _ (List.mem_append.mpr (.inr List.mem_cons_self))).symm⟩
  | data v s => simp [read,table,val]
  | total v i =>
    cases i with
    | zero => simp [read,table,val]
    | succ i =>
      have hi : i < (patterns (P v)).length := valid
      apply Bool.eq_iff_iff.mpr
      simp only [read,table,val,step_take hi [],Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
      constructor
      · rintro (⟨⟨s,h,m⟩,e⟩|⟨m,e⟩)
        · exact ⟨⟨s,List.mem_append.mpr (.inl h),m⟩,e⟩
        · exact ⟨⟨_,List.mem_append.mpr (.inr List.mem_cons_self),m⟩,e⟩
      · rintro ⟨⟨s,h,m⟩,e⟩
        rcases List.mem_append.mp h with l|r
        · exact .inl ⟨⟨s,l,m⟩,e⟩
        rw [List.mem_singleton.mp r] at m
        exact .inr ⟨m,e⟩

#print axioms pattern_count
#print axioms indegree
#print axioms out
#print axioms evaluates

theorem depends (f : V → Bool) (x : Gate V) {a b : Gate V → Bool}
    (same : ∀ y ∈ kids P x, a y=b y) : read P f a x = read P f b x := by
  cases x with
  | test v s j =>
    cases j with
    | zero => rfl
    | succ i =>
      have l := same _ List.mem_cons_self
      have r := same _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [read,table,l,r]
  | data v s =>
    have l := same _ List.mem_cons_self
    simp only [read,table,l]
  | total v j =>
    cases j with
    | zero => rfl
    | succ i =>
      have l := same _ List.mem_cons_self
      have r := same _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [read,table,l,r]

def owner : Gate V → V
  | .test v _ _ | .data v _ | .total v _ => v

def stage : Gate V → Nat
  | .test _ _ i => i
  | .data v _ => (P v).length+1
  | .total v j => (P v).length+2+j

theorem existing {L : List V} {i : Nat} (h : i < L.length) (d : V) : L.getD i d ∈ L := by
  simp [List.getD,List.getElem?_eq_getElem h]

theorem earlier (rank : V → Nat) (ordered : ∀ v, ∀ u ∈ P v, rank u < rank v)
    {x y : Gate V} (valid : Valid P x) (child : y ∈ kids P x) :
    Valid P y ∧ (rank (owner y) < rank (owner x) ∨
      (owner y = owner x ∧ stage P y < stage P x)) := by
  cases x with
  | test v s j =>
    cases j with
    | zero => exact False.elim (List.not_mem_nil child)
    | succ i =>
      obtain ⟨m,h⟩ := valid
      rcases List.mem_cons.mp child with he|he
      · subst y
        exact ⟨⟨m,by omega⟩, .inr ⟨rfl,Nat.lt_succ_self _⟩⟩
      rw [List.mem_singleton.mp he]
      exact ⟨Nat.le_refl _,.inl (ordered v _ (existing h v))⟩
  | data v s =>
    rw [List.mem_singleton.mp child]
    exact ⟨⟨valid,Nat.le_refl _⟩,.inr ⟨rfl,Nat.lt_succ_self _⟩⟩
  | total v j =>
    cases j with
    | zero => exact False.elim (List.not_mem_nil child)
    | succ i =>
      have h : i < (patterns (P v)).length := valid
      rcases List.mem_cons.mp child with he|he
      · subst y
        exact ⟨Nat.le_of_lt h,.inr ⟨rfl,by simp [stage]⟩⟩
      rw [List.mem_singleton.mp he]
      exact ⟨existing h [],.inr ⟨rfl,by simp only [stage]; omega⟩⟩

def block (v : V) : List (Gate V) :=
  (patterns (P v)).flatMap (fun s =>
    .data v s :: (List.range ((P v).length+1)).map (.test v s)) ++
  (List.range ((patterns (P v)).length+1)).map (.total v)

theorem block_size (v : V) : (block P v).length = 2^(P v).length * ((P v).length+3) + 1 := by
  let bundle := fun s => Gate.data v s :: (List.range ((P v).length+1)).map (.test v s)
  have each : ∀ L : List (List V), (L.flatMap bundle).length = L.length * ((P v).length+2) := by
    intro L
    induction L with
    | nil => simp
    | cons s ss ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,List.length_cons,Nat.succ_mul]
      simp only [bundle,List.length_cons,List.length_map,List.length_range]
      omega
  rw [block,List.length_append,List.length_map,List.length_range,each,pattern_count]
  rw [Nat.mul_succ (2^(P v).length) ((P v).length+2)]
  omega

theorem in_block {x : Gate V} (valid : Valid P x) : x ∈ block P (owner x) := by
  cases x with
  | test v s i =>
    obtain ⟨m,h⟩ := valid
    refine List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨s,m,?_⟩))
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le h),rfl⟩)
  | data v s =>
    exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨s,valid,List.mem_cons_self⟩))
  | total v i =>
    have h : i ≤ (patterns (P v)).length := valid
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le h),rfl⟩))

#print axioms earlier
#print axioms depends
#print axioms block_size
#print axioms in_block

def slot (a : Gate V → Bool) : Gate V → Option V
  | .data v s => if a (.test v s (P v).length) then some v else none
  | _ => none

def guesses : Gate V → V → Bool
  | .data _ s => fun y => decide (y ∈ s)
  | _ => fun _ => false

theorem cell (f : V → Bool) (a : Gate V → Bool) (x : Gate V) :
    table P (match slot P a x with | some v => f v | none => false) a x =
      read P f a x := by
  cases x with
  | test v s i => rfl
  | total v i => rfl
  | data v s =>
    cases h : a (.test v s (P v).length) <;> simp [slot,table,read,h]

theorem guard_true {f : V → Bool} {a : Gate V → Bool} {x : Gate V} {v : V}
    (act : slot P a x = some v)
    (right : ∀ y ∈ kids P x, a y=val P f y) :
    ∀ u ∈ P v, guesses x u = f u := by
  cases x with
  | test v s i => contradiction
  | total v i => contradiction
  | data y s =>
    have e := right _ List.mem_cons_self
    simp only [slot,e,val,List.take_length,decide_eq_true_eq] at act
    split at act
    · rename_i h
      have eq := Option.some.inj act
      subst v
      exact h
    · contradiction

#print axioms cell
#print axioms guard_true

end
end Phase6B.Guard
