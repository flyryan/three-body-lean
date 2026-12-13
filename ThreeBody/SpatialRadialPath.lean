module

public import ThreeBody.SpatialRadialMotion
public import ThreeBody.ScaleGravity

/-! # Ordinary Newtonian motion on a central ray with a drifting center -/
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

/-- Put the moving center of mass back into the expanding or contracting shape. -/
def position (C : Sundman.Arc) (M : Masses) (X V : Triple3) (T t : ℝ) :=
  shiftBy (M.center X + t • M.center V) ((radiusAt C T t / √(M.spread X)) • centered M X)

def velocityAt (C : Sundman.Arc) (M : Masses) (X V : Triple3) (T t : ℝ) :=
  shiftBy (M.center V) ((speedAt C T t / √(M.spread X)) • centered M X)

lemma position_rate (M : Masses) (X V : Triple3) (ht : t ∈ span C T) :
    HasDerivAt (position C M X V T) (velocityAt C M X V T t) t :=
  (((radius_rate C ht).div_const _).smul_const _).add (line_deriv _ _ _)

lemma position_ordinary (hx : Sundman.ordinary X) (V : Triple3) (ht : t ∈ span C T) :
    Sundman.ordinary (position C M X V T t) := by
  have ho := (shift_ordinary (M.center X) (centered M X)).mp (by rwa [restore])
  have hp := div_pos (radius_positive C ht) (Real.sqrt_pos.mpr (Sundman.size_pos M hx))
  rw [position,shift_ordinary,ordinary_edges]
  rw [ordinary_edges] at ho
  simp only [Prod.smul_snd,Prod.smul_fst,← smul_sub]
  exact ⟨smul_ne_zero hp.ne' ho.1,smul_ne_zero hp.ne' ho.2.1,smul_ne_zero hp.ne' ho.2.2⟩

lemma centered_binding (M : Masses) (X : Triple3) : M.binding (centered M X) = M.binding X := by
  simp only [Masses.binding,centered,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]

lemma energy_eq (h : FitsArc M X V C u) (hx : Sundman.ordinary X) (ht : t ∈ span C T) :
    M.energyOf (position C M X V T t) (velocityAt C M X V T t) = C.e := by
  have hi := Sundman.size_pos M hx
  have hp := radius_positive C ht
  have hr := div_pos (Real.sqrt_pos.mpr hi) hp
  have hb := Slice.scale_binding M (centered M X) hr
  rw [inv_div,centered_binding] at hb
  rw [position,velocityAt,shift_energy,Masses.energyOf,M.scale_spread,centered_spread,hb,
    div_pow,Real.sq_sqrt hi.le,div_mul_cancel₀ _ hi.ne']
  have ha := arc_energy C ht
  rw [h.gravity] at ha
  field_simp
  linarith only [ha]

lemma velocity_rate (h : FitsArc M X V C u) (hx : Sundman.ordinary X)
    (ha : Aligned M X V) (ht : t ∈ span C T) :
    HasDerivAt (velocityAt C M X V T) (M.accel (position C M X V T t)) t := by
  have hi := Sundman.size_pos M hx
  have hp := radius_positive C ht
  have hr := div_pos (Real.sqrt_pos.mpr hi) hp
  have hb := Slice.scale_accel M (centered M X) hr
  rw [inv_div,ha.2,smul_smul] at hb
  rw [position,shift_accel,hb]
  have hs : (√(M.spread X) / radiusAt C T t)^2 * (-M.binding X / M.spread X) =
      -(C.k / radiusAt C T t ^ 2) / √(M.spread X) := by
    rw [h.gravity,div_pow,Real.sq_sqrt hi.le]
    field_simp
  rw [hs]
  exact (((speed_change C ht).div_const _).smul_const _).add_const _

end RadialTime

end Horizon

end ThreeBody.Space
