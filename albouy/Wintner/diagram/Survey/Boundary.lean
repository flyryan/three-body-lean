module

public import Survey.Progression

@[expose] public section
namespace Survey
open Compass Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {α : Type} {m : Label → ℝ} {u : Row Label ℝ} {G : ℝ}
  {i j k l : Label} {A : Input} {D : Table ℝ}

namespace Progression
open Input Verdict

theorem legal (a b c d : ℚ) : (row a b c d).flat=true ∧
    separatePoints (row a b c d)=true := by
  change (row 0 0 0 0).flat=true ∧ separatePoints (row 0 0 0 0)=true
  decide +kernel

private def possible (x : Input) (f : Label → Label) : Bool :=
  decide ((∃ i,x.data (f i) i≠0) ∧ ∀ i j,x.data (f i) (f j)=x.data i j)

private theorem reversal (a b c d : ℚ) :
    nine.filter (possible (row a b c d))=[![3,2,1,0]] := by
  change nine.filter (possible (row 0 0 0 0))=[![3,2,1,0]]
  decide +kernel

theorem test_iff (a b c d : ℚ) : (row a b c d).test=true ↔ a=d ∧ b=c := by
  let x:=row a b c d
  let k (f : Label → Label) := decide (∀ i,x.mass (f i)=x.mass i)
  have s : nine.any x.keeps=true ↔ (nine.filter (possible x)).any k=true := by
    rw [List.any_eq_true,List.any_eq_true]
    simp only [List.mem_filter,possible,k,keeps,decide_eq_true_eq]
    constructor
    · rintro ⟨f,r,u,m,v⟩
      exact ⟨f,⟨r,u,v⟩,m⟩
    · rintro ⟨f,⟨r,u,v⟩,m⟩
      exact ⟨f,r,u,m,v⟩
  rw [Input.test,Bool.and_eq_true,and_iff_right (legal a b c d).1,s]
  change (nine.filter (possible (row a b c d))).any k=true ↔ _
  rw [reversal]
  simp only [List.any_cons,List.any_nil,Bool.or_false,k,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨(h 0).symm,(h 1).symm⟩
  · rintro ⟨rfl,rfl⟩ i
    fin_cases i <;> rfl

theorem classify (a b c d : ℚ) (p : 0<a) (q : 0<b) (r : 0<c) (s : 0<d) :
    outcome (row a b c d)=
      if a=d ∧ b=c then yes else
      if 63*b=63*d+22*a ∧ 63*c=63*a+22*d then centralGap else no := by
  have t : positive (row a b c d)=true := by
    rw [positive,decide_eq_true_eq]
    intro i
    fin_cases i
    · exact p
    · exact q
    · exact r
    · exact s
  obtain ⟨h,f⟩:=legal a b c d
  simp only [outcome,t,h,f,Bool.not_true,Bool.true_or,Bool.false_eq_true,ite_false,
    test_iff,covered,ite_true]
  by_cases b' : central (row a b c d)=true
  · simp [b',(gap a b c d).mp b']
  have h':=mt (gap a b c d).mpr b'
  simp [h',Bool.eq_false_iff.mpr b']

theorem near (δ : ℚ) (h : -126<δ) :
    outcome (row 63 148 107 (126+δ))=if δ=0 then centralGap else no := by
  rw [classify _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by linarith)]
  split_ifs <;> first | rfl | exfalso; grind

end Progression

end Survey
