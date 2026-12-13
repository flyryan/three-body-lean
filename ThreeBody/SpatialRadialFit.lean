module

public import ThreeBody.SpatialRadialInverse
public import ThreeBody.SpatialRadialCentral
public import ThreeBody.VelocityRay

/-! # Fitting a negative-energy radial arc to ordinary initial data -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

namespace RadialTime

variable {I K v ell y₀ : ℝ}

variable {C : Sundman.Arc}

structure FitsArc (M : Masses) (X V : Triple3) (C : Sundman.Arc) (u : ℝ) : Prop where
  interior : u ∈ Ioo 0 (2*π)
  energy : C.e = M.energyOf X V
  gravity : C.k = M.binding X * √(M.spread X)
  radius : C.radius u = √(M.spread X)
  velocity : C.velocity u = -(M.relative X V / √(M.spread X))

lemma has_velocity (C : Sundman.Arc) (v : ℝ) :
    ∃ u ∈ Ioo 0 (2*π), C.velocity u = -v := by
  let u := π + 2 * arctan (v / C.l)
  have hu : u ∈ Ioo 0 (2*π) := by
    unfold u
    constructor
    · linarith only [neg_pi_div_two_lt_arctan (v/C.l)]
    · linarith only [arctan_lt_pi_div_two (v/C.l)]
  refine ⟨u,hu,?_⟩
  apply (div_left_inj₀ C.speed.ne').mp
  apply Real.arctan_strictMono.injective
  rw [C.anomaly hu,neg_div,arctan_neg]
  unfold u
  ring

lemma Aligned.speed_sq (h : Aligned M X V) (hi : 0 < M.spread X) :
    (M.relative X V / √(M.spread X))^2 = M.spread V := by
  have hh := centered_spread M V
  rw [h.1,M.scale_spread,centered_spread] at hh
  rw [div_pow,Real.sq_sqrt hi.le,← hh]
  field_simp

theorem fit (hx : Sundman.ordinary X) (he : M.energyOf X V < 0)
    (h : Aligned M X V) : ∃ C u, FitsArc M X V C u := by
  have hi := Sundman.size_pos M hx
  have hb := Sundman.binding_pos M hx
  have hp : 0 < -2*M.energyOf X V := by linarith only [he]
  let C : Sundman.Arc :=
    ⟨M.binding X * √(M.spread X) / (-2*M.energyOf X V),√(-2*M.energyOf X V),
      by positivity,by positivity⟩
  have hc : C.e = M.energyOf X V := by
    simp only [C,Sundman.Arc.e,Real.sq_sqrt hp.le]
    ring
  have hk : C.k = M.binding X * √(M.spread X) := by
    simp only [C,Sundman.Arc.k,Real.sq_sqrt hp.le]
    exact div_mul_cancel₀ _ hp.ne'
  obtain ⟨u,hu,hv⟩ := has_velocity C (M.relative X V / √(M.spread X))
  refine ⟨C,u,hu,hc,hk,?_,hv⟩
  have hh := C.energy hu
  rw [hc,hk,hv,neg_sq,h.speed_sq hi,Masses.energyOf] at hh
  apply mul_left_cancel₀ hb.ne'
  linarith only [hh]

theorem FitsArc.time (h : FitsArc M X V C u) :
    instant M X V = C.elapsed u := by
  have hi := C.radius_pos h.interior
  have hs : (C.radius u)^2 = M.spread X := by
    have hp := (Real.sqrt_pos.mp (h.radius ▸ hi : 0 < √(M.spread X)))
    rw [h.radius,Real.sq_sqrt hp.le]
  have he : √(-2 * M.energyOf X V) = C.l := by
    rw [← h.energy,Sundman.Arc.e,show -2 * (-(C.l ^ 2)/2) = C.l^2 by ring,
        Real.sqrt_sq C.speed.le]
  have hr : -(C.radius u * C.velocity u) = M.relative X V := by
    rw [h.velocity,← h.radius]
    field_simp
  rw [instant,he,← hs,← hr]
  exact radial_exact C h.interior

end RadialTime

end Horizon

end ThreeBody.Space
