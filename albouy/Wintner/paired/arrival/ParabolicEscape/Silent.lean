module

public import ParabolicEscape.SpecialAngle

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}
open scoped Matrix

/-- With the 1 to √2 opening and opposite mass-weighted
    displacements, even the outer transverse force has no linear term. -/
lemma silent (p:0<a) (q:0<b) (c K:ℝ) : Flat (regular a b c) rays (split a b K) := by
  refine ⟨smooth a b c,?_⟩
  let x : ℝ→Chart:=fun t=>rays+t • split a b K
  have h₃ (t:ℝ) : x t 3=√2 := by simp [x,rays,split]
  have h₄ (t:ℝ) : x t 4=0 := by simp [x,rays,split]
  let u:=b*K/(a+b)
  have e : HasDerivAt (fun t=>near (x t)) u 0 := by
    have f : (fun t=>near (x t))=(fun t=>1+t*u) := by
      funext t
      simp [x,rays,split,near,u]
      ring
    rw [f]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add 1)
  have g : HasDerivAt (fun t=>far (x t)) (u-K) 0 := by
    have f : HasDerivAt (fun t=>x t 0) K 0 := by
      simpa [x,rays,split] using ((hasDerivAt_id' (0:ℝ)).mul_const K)
    exact e.sub f
  have m : near (x 0)=1 := by simp [x]
  have n : far (x 0)=1 := by simp [x]
  have d : HasDerivAt (fun t=>down a b c (x t)) 0 0 := by
    have z:=(((inverse_deriv e m).const_mul a).add ((inverse_deriv g n).const_mul b)).add_const
      (c/4 * invCube 0 (√2) 0)
    have eq:a*(-u*(√3^3)⁻¹)+b*(-(u-K)*(√3^3)⁻¹)=0 := by
      have :=add_pos p q
      dsimp [u]
      field_simp
      ring
    rw [eq] at z
    simpa only [down,along,h₃,h₄,Pi.add_apply] using z
  have l : HasDerivAt (fun t=>left (x t)) 0 0 := by
    simpa only [left,along,h₃,h₄] using axial_deriv e m
  have r : HasDerivAt (fun t=>right (x t)) 0 0 := by
    simpa only [right,along,h₃,h₄] using axial_deriv g n
  change HasDerivAt (fun t=>regular a b c (x t)) 0 0
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> simp only [regular,Pi.zero_apply,h₃,h₄]
  · simpa using ((r.sub l).const_mul (2*c))
  · simpa using (l.const_mul (2*c))
  · have j:= (l.const_mul (-a)).sub (r.const_mul b)
    simp only [mul_zero,sub_zero] at j
    exact j
  · simpa using (d.neg.mul_const (√2))
  · simpa using (d.neg.mul_const 0)

end ParabolicEscape
