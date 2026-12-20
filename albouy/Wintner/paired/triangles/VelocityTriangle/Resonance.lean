module

public import VelocityTriangle.Local

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}

/-- No derivative cancellation or special angle is required of the outer force. -/
structure Profile (K:ℝ) (D U A B: Chart) (F:Chart→Chart) : Prop where
  pos : 0<K
  norm : 9*‖D‖=2*K^3
  straight : U 0=0
  first : A 0=K
  zero : B 0=0
  tide : F U 0=0
  lead : (-2/9:ℝ) • A = (K^2)⁻¹ • D
  scale : ∀ (c:ℝ),0<c → ∀ x, F (c • x)=(c^2)⁻¹ • F x
  smooth : ContDiffAt ℝ 2 F U

/-- The two coefficients in the first post-linear correction. -/
def resonant (K:ℝ) (A W:Chart) := (-3/5 * W 0 / K) • A
def adjust (W C:Chart) := (9/4:ℝ) • (W+(5/3:ℝ) • C)

lemma adjust_zero (p:0<K) (a:A 0=K) (W:Chart) :
    adjust W (resonant K A W) 0=0 := by
  simp only [adjust,resonant,Pi.smul_apply,Pi.add_apply,smul_eq_mul,a]
  field_simp
  ring

lemma match_rate (p:0<K) (a:A 0=K) (g:(-2/9:ℝ) • A = (K^2)⁻¹ • D)
    (W:Chart) (s:ℝ) :
    bend (resonant K A W) (adjust W (resonant K A W)) s =
      W + (-2/K^3*delay (resonant K A W) (adjust W (resonant K A W)) s 0) • D := by
  have e:D=(-2*K^2/9) • A := by
    rw [show -2*K^2/9 = K^2*(-2/9) by ring,mul_smul,g,smul_inv_smul₀ (by positivity)]
  have f:=adjust_zero p a W
  rw [e,bend,delay,Pi.add_apply,f,add_zero,Pi.smul_apply,smul_eq_mul]
  unfold adjust resonant
  rw [Pi.smul_apply,smul_eq_mul,a]
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

lemma Profile.has_tide (g:Profile K D U A B F) :
    ∃ W, Expansion F U A W := by
  have d:DifferentiableAt ℝ (fun t:ℝ=>F (U+t • A)) 0 :=
    DifferentiableAt.comp (f:=fun t:ℝ=>U+t • A) _ (by
      simpa using g.smooth.differentiableAt (by norm_num)) (by fun_prop)
  exact ⟨_,g.smooth,d.hasDerivAt⟩

end VelocityTriangle
