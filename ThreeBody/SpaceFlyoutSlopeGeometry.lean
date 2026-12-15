module

public import ThreeBody.SpaceFlyoutSlopeChoice

/-! # Three-dimensional Jacobi launch coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Inclined
open BoundedPair (binding binding_pos)
open Flyout (left right)
open Tilt (base normal axis base_norm normal_norm axis_norm oblique)
variable {p q : ℝ} {K H W : E} {ξ : ℂ} {τ : ℂ → E} {F : ℂ → ℝ}

/-- Specify the pair difference and spectator offset, anchoring the
inner centre of mass at the origin. -/
def place (M : Masses) (x y : E) : Triple3 :=
  (y,(-right M) • x,left M • x)

lemma placed_pair (M : Masses) (x y : E) : pair (place M x y) = x := by
  rw [place,pair,←sub_smul,sub_neg_eq_add,Flyout.split,one_smul]

lemma placed_offset (M : Masses) (x y : E) : Flyout.offset M (place M x y) = y := by
  rw [Flyout.offset,placed_pair,place]
  module

def crossPlane (ξ : ℂ) : E := !₂[0,ξ.re,ξ.im]

lemma cross_norm (ξ : ℂ) : ‖crossPlane ξ‖ = ‖ξ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm3,Complex.sq_norm]
  simp [crossPlane,Complex.normSq_apply,pow_two]

lemma cross_normal (ξ : ℂ) : ⟪base,crossPlane ξ⟫ = 0 := by simp [dot3,crossPlane,base]

lemma cross_cont : Continuous crossPlane := by
  have h : Continuous (fun z : ℂ => fun i : Fin 3 => crossPlane z i) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [crossPlane] <;> fun_prop
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp h

lemma place_cont {X : Type} [TopologicalSpace X] {x y : X → E} (M : Masses)
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun a => place M (x a) (y a)) :=
  hy.prodMk ((hx.const_smul (-right M)).prodMk (hx.const_smul (left M)))

namespace Layout

variable (A : Layout M)

def points := place M (A.a • base) (A.R • axis)
def transverse (ξ : ℂ) := A.a⁻¹ • crossPlane ξ
def launch (p : ℝ) (H : E) (ξ : ℂ) := place M (A.transverse ξ) (p • axis + H)

lemma x0 : pair A.points = A.a • base := placed_pair _ _ _
lemma y0 : Flyout.offset M A.points = A.R • axis := placed_offset _ _ _
lemma u0 (p : ℝ) (H : E) (ξ : ℂ) : pair (A.launch p H ξ) = A.transverse ξ :=
  placed_pair _ _ _
lemma v0 (p : ℝ) (H : E) (ξ : ℂ) : Flyout.offset M (A.launch p H ξ) = p • axis + H :=
  placed_offset _ _ _

lemma inner_radius : innerRadius A.points = A.a := by
  rw [innerRadius,A.x0,norm_smul_of_nonneg A.ha.le,base_norm,mul_one]

lemma outer_radius : ‖Flyout.offset M A.points‖ = A.R := by
  rw [A.y0,norm_smul_of_nonneg A.hR.le,axis_norm,mul_one]

lemma transverse_norm (ξ : ℂ) : ‖A.transverse ξ‖ = ‖ξ‖/A.a := by
  rw [transverse,norm_smul_of_nonneg (inv_pos.mpr A.ha).le,cross_norm,inv_mul_eq_div]

lemma across (p : ℝ) (H : E) (ξ : ℂ) :
    Bundle.dial (spin A.points (A.launch p H ξ)) = ξ := by
  rw [spin,A.x0,A.u0,transverse]
  have ha := A.ha.ne'
  apply Complex.ext <;> simp [Bundle.dial,moment,base,crossPlane] <;> field_simp

lemma ordinary : Sundman.ordinary A.points := by
  have hd : A.d ≤ separation A.points := by
    have h := BoundedPair.below (P:=A.points) M (L:=2*A.a) (by rw [A.inner_radius];linarith only [A.ha])
    rw [Detection.outerRadius,A.outer_radius,R] at h
    linarith only [h]
  exact Ejection.outside_regular (A.hd.trans_le hd) (A.ha.trans_eq A.inner_radius.symm)

end Layout

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
