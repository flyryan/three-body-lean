module

public import ParabolicEscape.Smooth

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}
open scoped Matrix

/-- For a longitudinal variation, the derivative of the axial force
    is zero exactly at this angle. -/
lemma inverse_deriv {d:ℝ→ℝ} (h:HasDerivAt d a 0) (g:d 0=1) :
    HasDerivAt (fun t=>invCube (d t) (√2) 0) (-a*(√3^3)⁻¹) 0 := by
  have b:=((h.pow 2).add_const ((√2:ℝ)^2)).add_const (0^2)
  have w:d 0^2+√2^2+(0:ℝ)^2=3 := by rw [g,Real.sq_sqrt (by norm_num)];norm_num
  have i: d 0^2+√2^2+(0:ℝ)^2≠0 := w ▸ by norm_num
  have c:=((b.sqrt i).pow 3).inv (by
    simp only [Pi.pow_apply,w]
    positivity)
  unfold invCube
  convert c using 1
  simp only [Pi.pow_apply,w]
  norm_num [g]
  field_simp
  nlinarith [congrArg (fun s=>s*a) (Real.sq_sqrt (by norm_num: (0:ℝ)≤3))]

lemma axial_deriv {d:ℝ→ℝ} (h:HasDerivAt d a 0) (g:d 0=1) :
    HasDerivAt (fun t=>d t*invCube (d t) (√2) 0) 0 0 := by
  have y:=h.mul (inverse_deriv h g)
  rw [g,show invCube 1 (√2) 0=(√3^3)⁻¹ by
    unfold invCube
    rw [Real.sq_sqrt (by norm_num)]
    norm_num] at y
  ring_nf at y
  exact y

end ParabolicEscape
