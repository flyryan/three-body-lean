module

public import ThreeBody.SpaceFlyoutRadialSign

/-! # Factoring the exact radial derivative into amplitude and phase -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
open Complex (I)

lemma phasor_re (a : ℝ) : (phasor a).re = cos a :=
  Complex.exp_ofReal_mul_I_re _

lemma phasor_im (a : ℝ) : (phasor a).im = sin a :=
  Complex.exp_ofReal_mul_I_im _

lemma Leg.radius_sq (g : Leg M f) (ht : g.T < t) :
    HasDerivAt (fun u => lengthAt f u ^ 2 / 2) (pairing f t) t := by
  apply BoundedPair.patch_rate (g:=pairing f)
    (((g.length_cont ht.le).pow 2).div_const _) (g.pairing_cont ht)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht),(g.physical ht.le).isolated]
    with u hu ho
  exact Detection.squared_rate ((g.physical hu.le).regular ho).2.1.hasDerivAt

namespace Clock
variable (g : Clock M f)

/-- An unwrapped mean phase. -/
def phase (t : ℝ) := g.periodRate*t + g.angle + g.correction t

lemma factorization (h : 0 < (g.localPhase t).re) :
    (↑‖g.average t‖:ℂ)*phasor (g.phase t) =
      g.eccentric t * phasor (-g.sine t) := by
  have ho : (↑‖g.average t‖:ℂ) * phasor (g.correction t) = g.localPhase t := by
    rw [correction,offset_eq h,←g.local_norm t]
    exact Complex.norm_mul_exp_arg_mul_I _
  rw [phase,phasor_add,mul_comm (phasor _),←mul_assoc,ho,localPhase,
    Frequency.average]
  change g.eccentric t * phasor (-(g.sine t+g.periodRate*t)) *
    phasor (-g.angle) * phasor (g.periodRate*t+g.angle) = _
  rw [mul_assoc,mul_assoc,←phasor_add,←phasor_add]
  congr 2
  ring

lemma components (h : 0 < (g.localPhase t).re) :
    ‖g.average t‖*sin (g.phase t) = indicator (g.cosine t) (g.sine t) ∧
    ‖g.average t‖*cos (g.phase t) =
      g.cosine t*cos (g.sine t)+g.sine t*sin (g.sine t) := by
  have he : g.eccentric t = (⟨g.cosine t,g.sine t⟩ : ℂ) :=
    Complex.re_add_im (⟨g.cosine t,g.sine t⟩ : ℂ)
  have hi := congrArg Complex.im (g.factorization h)
  have hr := congrArg Complex.re (g.factorization h)
  simp only [he,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    phasor_im,phasor_re,sin_neg,cos_neg] at hi hr
  unfold indicator
  constructor
  · linarith only [hi]
  · linarith only [hr]

lemma unit_limit : Tendsto (fun t => ‖g.average t‖) atTop (𝓝 1) := by
  simpa only [Complex.norm_exp_ofReal_mul_I] using (g.error.limit (by decide)).norm

lemma alignment : ∀ᶠ t in atTop, ∃ d : ℝ, 0 < d ∧ pairing f t = d*sin (g.phase t) := by
  have ho : -(g.root^2)/2 < 0 := div_neg_of_neg_of_pos
    (neg_neg_of_pos (sq_pos_of_pos g.positive)) two_pos
  have ht := (g.energy.limit (by decide)).eventually (gt_mem_nhds ho)
  have hs := (g.unit_limit.pow 2).eventually (gt_mem_nhds (by norm_num : (1:ℝ)^2 < 2))
  filter_upwards [g.late,g.local_window,ht,hs,
    g.unit_limit.eventually (lt_mem_nhds zero_lt_one)] with t hT hw hn hq hp
  have hh := g.eccentric_norm t
  have hu : g.sine t ^ 2 < 2 := by linarith only [hh,hq,sq_nonneg (g.cosine t)]
  obtain ⟨u,hu,he⟩ := indicator_aligned hu (g.angular_gap hT hn)
  have hi := (g.components (lt_of_lt_of_le (by norm_num) hw.1)).1
  rw [he,Frequency.sine] at hi
  have hl := g.positive
  have hk := gm_pos M
  refine ⟨‖g.average t‖*gm M/(u*g.root),by positivity,?_⟩
  field_simp at hi ⊢
  linarith only [hi]

end Clock

end RadialPhase
end Tidal

end ThreeBody.Space
