module

public import ThreeBody.SpaceFlyoutDetection

/-! # Six division-free comparisons of physical data -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal

namespace Detection
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j : ℝ}

/-- Six strict polynomial comparisons. The inputs are the two mass
sums after multiplication by gravity (k and n), the outer attraction g,
the unscaled mass of the pair p, and five state polynomials. -/
structure Six (p k g n h u V D J : ℝ) : Prop where
  binding : 0 < h
  outward : 0 < D
  distance : 4*p^2*u < V*h^2
  radial : 256*n^2*p^6*V < 9*D^4
  work : 1024*g^4*p^12*u^3 < k^2*D^4*V^2*h^6
  torque : 36*g^2*p^6*u^2 < J*D^2*V*h^4

/-- No divisions in the observer coordinates. These vectors are
the outer Jacobi position and velocity multiplied by the inner mass. -/
def observer (M : Masses) (P : Triple3) : E :=
  (M.m₂+M.m₃) • (P.1-P.2.1) - M.m₃ • pair P

/-- The only operations are addition, subtraction, multiplication
and strict comparison. The dot products are bilinear over the reals. -/
def Test (M : Masses) (P Z : Triple3) :=
  Six (M.m₂+M.m₃) (gm M) (attraction M) (gravity M)
    (4*(gm M)^2 - ⟪pair P,pair P⟫*⟪pair Z,pair Z⟫^2)
    (256*(gm M)^4*⟪pair P,pair P⟫)
    ⟪observer M P,observer M P⟫ ⟪observer M P,observer M Z⟫
    ⟪spin P Z,spin P Z⟫

lemma observer_eq (M : Masses) (P : Triple3) :
    observer M P = (M.m₂+M.m₃) • Flyout.offset M P := by
  have hp := add_pos M.h₂ M.h₃
  rw [Flyout.offset,smul_sub,smul_smul,Flyout.right,mul_div_cancel₀ _ hp.ne',observer]

lemma outer_dot (M : Masses) (P Z : Triple3) :
    ⟪observer M P,observer M Z⟫ = (M.m₂+M.m₃)^2 * Flyout.speed M P Z * outerRadius M P := by
  rw [observer_eq,observer_eq,real_inner_smul_left,real_inner_smul_right,
    Flyout.speed,Early.outward,outerRadius]
  rcases eq_or_ne (Flyout.offset M P) 0 with hh|hh
  · simp [hh]
  have hp := (norm_pos_iff.mpr hh).ne'
  field_simp

lemma outer_square (M : Masses) (P : Triple3) :
    ⟪observer M P,observer M P⟫ = (M.m₂+M.m₃)^2 * outerRadius M P ^ 2 := by
  rw [observer_eq,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,outerRadius]
  ring

lemma test_eq :
    Test M P Z ↔
      Six (M.m₂+M.m₃) (gm M) (attraction M) (gravity M) (binding M P Z)
        (256*(gm M)^4*(innerRadius P)^2)
        ((M.m₂+M.m₃)^2 * outerRadius M P ^ 2)
        ((M.m₂+M.m₃)^2 * Flyout.speed M P Z * outerRadius M P)
        (‖spin P Z‖^2) := by
  rw [Test,outer_square,outer_dot,binding,innerRadius,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rw [← pow_mul]

lemma Test.outer (h : Test M P Z) : 0 < outerRadius M P := by
  have hm := (test_eq.mp h).outward
  by_contra! hz
  have he := le_antisymm hz (show 0 ≤ outerRadius M P from norm_nonneg _)
  rw [he,mul_zero] at hm
  exact lt_irrefl _ hm

lemma Test.inner (h : Test M P Z) : 0 < innerRadius P := by
  have hm := (test_eq.mp h).torque
  by_contra! hz
  have he : pair P = 0 := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
  have hk : ‖spin P Z‖^2 = 0 := by rw [spin,moment_norm,he]; simp
  rw [hk,zero_mul,zero_mul,zero_mul] at hm
  exact (not_lt_of_ge (by positivity)) hm

lemma length_square (hb : 0 < binding M P Z) :
    256*(gm M)^4*(innerRadius P)^2 = (binding M P Z)^2*(length M P Z)^2 := by
  rw [← mul_pow,length,mul_div_cancel₀ _ hb.ne']
  ring

end Detection

end Tidal

end ThreeBody.Space
