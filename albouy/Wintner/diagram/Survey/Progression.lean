module

public import Survey.Verdict

@[expose] public section
namespace Survey
open Compass Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {α : Type} {m : Label → ℝ} {u : Row Label ℝ} {G : ℝ}
  {i j k l : Label} {A : Input} {D : Table ℝ}

namespace Progression
open Input

def row (a b c d : ℚ) := build a b c d 1 4 9 1 4 1

noncomputable section

def u₀ (i : Label) : V ℝ := ![(i.val:ℝ),0,0]

lemma diagram (a b c d : ℚ) : edge u₀=(row a b c d).squares := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [edge,u₀,row,squares,build,dotProduct,Fin.sum_univ_succ]

def acceleration (m : Label → ℝ) (i : Label) :=
  ∑ k, (m k * (|(k.val:ℝ)-i.val|)⁻¹^3) * ((k.val:ℝ)-i.val)

lemma relative_eq (m : Label → ℝ) (i j : Label) :
    relative m u₀ i j=(acceleration m i-acceleration m 0)*j.val := by
  have r (k l : Label) : len (u₀ k-u₀ l)=|(k.val:ℝ)-l.val| := by
    simp [len,root_real,u₀,dotProduct,Fin.sum_univ_succ,←sq,Real.sqrt_sq_eq_abs]
  have s (k l : Label) :
      (u₀ k-u₀ l) ⬝ᵥ (u₀ j-u₀ 0)=((k.val:ℝ)-l.val)*j.val := by
    simp [u₀,dotProduct,Fin.sum_univ_succ]
  rw [relative,sub_dotProduct,sub_mul]
  simp only [force,sum_dotProduct,smul_dotProduct,r,s,smul_eq_mul,
    acceleration,Finset.sum_mul,mul_assoc]

lemma indexed (m : Label → ℝ) : Proportional m u₀ ↔
    ∀ i : Label, acceleration m i-acceleration m 0=
      (acceleration m 1-acceleration m 0)*i.val := by
  have h (i j : Label) : inner u₀ i j=(i.val:ℝ)*j.val := by
    simp [inner,u₀,dotProduct,Fin.sum_univ_succ]
  have p : edge u₀ 1 0=1 := by
    change inner u₀ 1 1=1
    norm_num [h]
  simp only [Proportional,relative_eq,h,p,mul_one]
  constructor
  · intro d i
    simpa using d i 1
  intro a i j
  rw [a i]
  simp [mul_assoc]

set_option maxHeartbeats 1400000 in
theorem balanced (m : Label → ℝ) : Proportional m u₀ ↔
    63*m 1=63*m 3+22*m 0 ∧ 63*m 2=63*m 0+22*m 3 := by
  rw [indexed]
  constructor
  · intro h
    have p:=h 2
    have q:=h 3
    norm_num [acceleration,Four.Label,Fin.sum_univ_succ] at p q
    constructor <;> linarith
  · rintro ⟨a,b⟩ i
    fin_cases i <;> norm_num [acceleration,Four.Label,Fin.sum_univ_succ] <;> linarith

end

theorem gap (a b c d : ℚ) : central (row a b c d)=true ↔
    63*b=63*d+22*a ∧ 63*c=63*a+22*d := by
  rw [central_iff (diagram a b c d),balanced]
  change 63*(b:ℝ)=63*(d:ℝ)+22*a ∧ 63*(c:ℝ)=63*(a:ℝ)+22*d ↔ _
  norm_cast

end Progression

end Survey
