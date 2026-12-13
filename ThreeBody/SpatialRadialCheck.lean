module

public import ThreeBody.SpatialCentralCheck

/-! # A decision using exact rational initial positions and velocities -/
@[expose] public section
open Set Real
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Space.Horizon.RadialTime

variable {p : Parameters} {Q V : Triple 3} {A B C J : Vec 3}

lemma radial_equation (p : Parameters) (Q V : Triple 3) :
    p.radial Q V = true ↔
      p.real.spread (embed Q) * p.real.spread (embed V) =
        p.real.relative (embed Q) (embed V)^2 := by
  rw [radial,decide_eq_true_eq,← p.size_cast,← p.size_cast,← p.relative_cast,
    inward,neg_sq]
  norm_cast

lemma centered_velocity {M : Masses} {X Y : Triple3} (hx : Sundman.ordinary X)
    (hh : M.spread X*M.spread Y = M.relative X Y ^ 2) :
    centered M Y = (M.relative X Y / M.spread X) • centered M X := by
  have hi := Sundman.size_pos M hx
  apply sub_eq_zero.mp
  apply centered_null (M := M)
  · have hs (b : ℝ) (v : Triple3) : M.center (b • v) = b • M.center v := by
      simp only [Masses.center,Prod.smul_fst,Prod.smul_snd]
      module
    rw [Release.center_sub,center_zero,hs,center_zero,smul_zero,sub_zero]
  have hc : M.relative (centered M X) (centered M Y) = M.relative X Y := by
    simp only [Masses.relative,centered,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]
  rw [residual_value,centered_spread,centered_spread,hc]
  field_simp
  linarith only [hh]

/-- The test uses only rational operations, including exact zero tests
for expressions involving square roots. -/
def atBound (p : Parameters) (Q V : Triple 3) := p.radial Q V && p.central Q

theorem atBound_iff (p : Parameters) (V : Triple 3) (hx : Sundman.ordinary (embed Q)) :
    p.atBound Q V = true ↔ Aligned p.real (embed Q) (embed V) := by
  rw [atBound,Bool.and_eq_true,radial_equation,central_iff p hx]
  constructor
  · exact fun h => ⟨centered_velocity hx h.1,h.2⟩
  intro h
  have hi := Sundman.size_pos p.real hx
  refine ⟨?_,h.2⟩
  have hv := h.speed_sq hi
  rw [div_pow,Real.sq_sqrt hi.le,div_eq_iff hi.ne'] at hv
  exact (mul_comm _ _).trans hv.symm

end ThreeBody.Exact.Parameters
