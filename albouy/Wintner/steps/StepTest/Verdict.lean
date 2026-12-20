module

public import StepTest.Progression

@[expose] public section
namespace StepTest
open Set Filter Topology Horizon Tilt Four Compass Survey EqualStep
open scoped Matrix
variable {m : Label→ℝ} {u : Row Label ℝ} {I : Set ℝ} {G : ℝ}
  {q v : ℝ→Row Label ℝ} {σ : Equiv.Perm Label} {x : Input}


open Verdict

/-- Use the six original squared lengths. Only the residual central case
can change here. -/
def answer (x : Input) : Verdict :=
  if outcome x=centralGap ∧ progression x=true then no else outcome x

theorem answer_ok (g : 0<G) (x : Input) :
    Specification G x (answer x) ∧
      (answer x=centralGap → ∀ u,edge u=x.squares → ∀ σ : Equiv.Perm Label,
        ¬Spaced (u ∘ σ)) := by
  have k:=outcome_ok g x
  rw [answer]
  split
  · rename_i h
    obtain ⟨l,f⟩:=h
    rw [l] at k
    refine ⟨⟨k.1,?_⟩,by simp⟩
    rintro ⟨u,b,d⟩
    have p : positive x=true := by
      by_contra he
      simp [outcome,Bool.eq_false_iff.mpr he] at l
    obtain ⟨_,a,_,z⟩:=k.2 u b
    obtain ⟨σ,c⟩:=(progression_iff b a).mp f
    exact z (in_order (positive_iff.mp p) g a c d)
  · rename_i h
    refine ⟨k,?_⟩
    intro hz u b σ s
    rw [hz] at k
    exact h ⟨hz,(progression_iff b (k.2 u b).2.1).mpr ⟨σ,s⟩⟩

theorem refined (g : 0<G) (x : Input) :
    Specification G x (answer x) := (answer_ok g x).1

theorem ordered (a b c d : ℚ) (p : 0<a) (q : 0<b) (r : 0<c) (s : 0<d) :
    answer (Progression.row a b c d) = if a=d ∧ b=c then yes else no := by
  have v : progression (Progression.row a b c d)=true := by
    change progression (Progression.row 0 0 0 0)=true
    rw [progression,decide_eq_true_eq]
    exact ⟨0,1,2,3,by decide +kernel⟩
  rw [answer,Progression.classify a b c d p q r s,v]
  split_ifs <;> simp_all

theorem changing_last (g : 0<G) {s : ℚ} (h : 0<s) :
    ¬Possible G (Progression.row 63 148 107 s) := by
  have y:=refined g (Progression.row 63 148 107 s)
  rw [ordered _ _ _ _ (by norm_num) (by norm_num) (by norm_num) h,ite_eq_right] at y
  · exact y.2
  · norm_num

end StepTest
