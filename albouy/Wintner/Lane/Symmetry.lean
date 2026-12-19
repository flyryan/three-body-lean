module

public import Lane.List

@[expose] public section
noncomputable section
namespace Lane
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
open Outbound.Example
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {u b : Row ι ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {i j a b₁ c d o l : ι}

namespace Mark
variable (s : Mark ι)

lemma distinct : Apart s.velocity := by
  intro i j u e
  have a : s.X₀ i=s.X₀ j := congrFun e 0
  have b : s.Y₀ i=s.Y₀ j := congrFun e 1
  by_cases h : i=s.a ∨ i=s.b ∨ i=s.c
  · rcases h with f|f|f <;> subst i
    · by_cases t : j=s.b
      · norm_num [Y₀,t,s.ab.symm] at b
      simp [Y₀,t,u.symm] at b
    · by_cases t : j=s.a
      · norm_num [Y₀,t,s.ab.symm] at b
      simp [Y₀,t,u.symm,s.ab.symm] at b
    by_cases t : j=s.a
    · norm_num [Y₀,t,s.ca,s.cb] at b
    by_cases v : j=s.b
    · norm_num [Y₀,v,s.ca,s.cb,s.ab.symm] at b
    exact (s.above _ t v u.symm).ne' (a.symm.trans (by simp [X₀]))
  by_cases r : j=s.a ∨ j=s.b ∨ j=s.c
  · push Not at h
    exact (s.above _ h.1 h.2.1 h.2.2).ne' (a.trans (by simp [X₀,r]))
  simp only [X₀,ite_eq_right h,ite_eq_right r,add_left_inj,Nat.cast_inj] at a
  exact u ((Fintype.equivFin ι).injective (Fin.ext a))

omit [Fintype ι] in
lemma mass (g : m s.a=m s.b) (i : ι) : m (s.swap i)=m i := by
  rcases eq_or_ne i s.a with h|h
  · rw [h,swap,Equiv.swap_apply_left,g]
  rcases eq_or_ne i s.b with v|v
  · rw [v,swap,Equiv.swap_apply_right,g]
  rw [swap,Equiv.swap_apply_of_ne_of_ne h v]

lemma both :
    Linked s.swap X false s.velocity ∧ Linked s.swap X false s.shift := by
  have h (i) : s.velocity i=move X false (s.velocity (s.swap i)) ∧
      s.shift i=move X false (s.shift (s.swap i)) := by
    by_cases t : i=s.a
    · rw [t,swap,Equiv.swap_apply_left]
      constructor <;> funext j <;> fin_cases j <;>
        norm_num [velocity,shift,X₀,Y₀,move,mirror,Outbound.Example.X,s.ab.symm,Matrix.vec3_dotProduct]
    by_cases v : i=s.b
    · rw [v,swap,Equiv.swap_apply_right]
      constructor <;> funext j <;> fin_cases j <;>
        norm_num [velocity,shift,X₀,Y₀,move,mirror,Outbound.Example.X,s.ab.symm,Matrix.vec3_dotProduct]
    rw [swap,Equiv.swap_apply_of_ne_of_ne t v]
    constructor <;> funext j <;> fin_cases j <;>
      norm_num [velocity,shift,Y₀,move,mirror,Outbound.Example.X,t,v,Matrix.vec3_dotProduct]; ring
  constructor <;> intro i j <;> rw [move_sub]
  · exact congrArg₂ (·-·) (h i).1 (h j).1
  exact congrArg₂ (·-·) (h i).2 (h j).2

end Mark

end Lane
