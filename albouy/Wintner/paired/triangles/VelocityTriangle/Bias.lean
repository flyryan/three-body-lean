module

public import VelocityTriangle.Radius

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}

def bias (K:ℝ) (C L:Chart) (s:ℝ) : ℝ :=
  s * (extra C L s 0)^2 * (3*K+2*s^4*extra C L s 0) /
      (K^3 * (base K C L s)^2)
@[simp] lemma bias_zero (K:ℝ) (C L:Chart) : bias K C L 0=0 := by simp [bias]

lemma bias_cont (p:0<K) (w:0<base K C L s) : ContinuousAt (bias K C L) s := by
  unfold bias
  fun_prop (disch:=positivity)

lemma gain_identity (u:0<a) (w:0<a+s^7*x 0) :
    (a^2)⁻¹ + s^7 * gain a s (x 0) = ((a+s^7*x 0)^2)⁻¹ := by
  unfold gain
  field_simp
  ring

lemma bias_identity (p:0<K) (v:0<base K C L s) :
    (K^2)⁻¹ + s^6*(-2/K^3*delay C L s 0) + s^7*bias K C L s =
    ((base K C L s)^2)⁻¹ := by
  rw [bias]
  have m : s^6 = s^4*s^2 := by ring
  rw [m,mul_assoc (s^4),show s^2*(-2/K^3*delay C L s 0) =
      -2/K^3*extra C L s 0 by rw [extra,Pi.smul_apply,smul_eq_mul];ring]
  field_simp
  unfold base
  ring

lemma split_gravity (p:0<K) (r:Radius K (base K C L s) s) (u:‖x‖≤1)
    (a:(-2/9:ℝ) • A = (K^2)⁻¹ • D) :
    (-2/9*s^8) • A + s^14 • ((-2/K^3*delay C L s 0) • D) +
      s^15 • (bias K C L s • D + close (base K C L s) D s x) =
      (s^8/(base K C L s+s^7*x 0)^2) • D := by
  have v:=r.pos p
  have w:=(r.close p u).2.2
  rw [mul_comm, mul_smul,a,close,←add_smul,smul_smul,smul_smul,smul_smul,
    ←add_smul,←add_smul,div_eq_mul_inv (s^8),←gain_identity v w,←bias_identity p v]
  congr 1
  ring

end VelocityTriangle
