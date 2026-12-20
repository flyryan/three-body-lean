module

public import Harbor.Survey

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
lemma Admits.time (h : Admits N H K L X U W) (s : ℝ) :
    Admits N (s • H) (s^2 • K) (s^3 • L) X (s • U) (s^2 • W) := by
  obtain ⟨x,u,a,b,c⟩:=h
  simp only [Admits,dotProduct_smul,smul_dotProduct,smul_eq_mul,x,u,mul_zero,true_and]
  exact ⟨by linear_combination s*a,by linear_combination s^2*b,by linear_combination s^3*c⟩

lemma Admits.large (h : Admits N H K L X U W) (s : ℝ) (p : 0<t) :
    Admits N (s • H) (s^2 • K) (s^3 • L) (t⁻¹ • X) ((s/t) • U)
      ((s/t)^2 • (t • W)) := by
  have e:=(h.smul t⁻¹).time s
  simpa only [smul_smul,←div_eq_mul_inv,show (s/t)^2*t=s^2/t by field_simp] using e

lemma Admits.small (h : Admits N H K L X U W) {r : ℝ} (p : 0<r) :
    Admits N ((r * √r) • H) ((r * √r)^2 • K) ((r * √r)^3 • L) (r⁻¹ • X)
      (√r • U) (r^2 • W) := by
  have e:=(h.smul r⁻¹).time (r*√r)
  rw [smul_smul,smul_smul,show r*√r*r⁻¹=√r by field_simp,
      show (r*√r)^2*r⁻¹=r^2 by rw [mul_pow,Real.sq_sqrt p.le]; field_simp] at e
  exact e

end Harbor
