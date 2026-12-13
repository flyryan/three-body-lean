module

public import ThreeBody.SpatialRebase

/-! # A closed ball of initial data for the normalized polynomial equations -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Steps

variable {v w : ℝ → Sphere} {A B : Sphere} {N j : ℕ} {b d ε δ : ℝ}

/-- Euclidean squared length in all 26 real coordinates. The norm used for
error estimates is instead the maximum norm on the eight blocks. -/
def sq (B : Sphere) := sizeSq B.1 + B.2.1^2 + B.2.2^2

lemma length_nonneg (B : Sphere) : 0 ≤ sq B := by
  unfold sq
  have := sizeSq_nonneg B.1
  positivity

lemma sq_smul (a : ℝ) (B : Sphere) : sq (a • B) = a^2 * sq B := by
  simp only [sq,Prod.smul_fst,Prod.smul_snd,sizeSq_smul,smul_eq_mul]
  ring

lemma sq_pack (p : Phase) (T : ℝ) : sq (pack p T) = 1 := by
  unfold sq
  rw [add_comm _ ((pack p T).2.2^2),←add_assoc]
  exact pack_unit _ _

lemma block_bound (h : sq B ≤ 1) : ‖B‖ ≤ 1 := by
  have hn := sizeSq_nonneg B.1
  unfold sq at h
  rw [Prod.norm_def,max_le_iff]
  constructor
  · nlinarith only [h,sq_nonneg B.2.1,sq_nonneg B.2.2,norm_square_le B.1]
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  constructor
  · nlinarith only [h,hn,sq_nonneg B.2.2,sq_abs B.2.1]
  nlinarith only [h,hn,sq_nonneg B.2.1,sq_abs B.2.2]

lemma dot_sub (p q r : Phase) : dot p (q-r) = dot p q - dot p r := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub,inner_sub_right]
  ring

lemma sq_rate (hd : HasDerivAt v (k • sphereField M e (v t)) t) :
    HasDerivAt (fun s => sq (v s))
      (2*k*chi M e (v t)*(1 - sq (v t))) t := by
  have hu : HasDerivAt (fun s => (v s).2.1) (k • sphereField M e (v t)).2.1 t := hd.snd.fst
  have hw : HasDerivAt (fun s => (v s).2.2) (k • sphereField M e (v t)).2.2 t := hd.snd.snd
  convert! ((sizeSq_deriv hd.fst).add (hu.pow 2)).add (hw.pow 2) using 1
  simp only [scaled_sphere,dot_sub,dot_right,←sizeSq_eq,sq]
  unfold chi
  ring

end Steps

end ThreeBody.Space
