module

public import ThreeBody.SpaceFlyoutCoulombGuard

/-! # Extracting the finite part after subtracting the logarithm -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
theorem TightFloor.affine {F G r s : ℝ → ℝ} (h : TightFloor f F b)
    (hr : Tendsto r atTop (𝓝 1)) (hs : Tendsto s atTop (𝓝 0))
    (he : ∀ᶠ t in atTop, G t = r t*F t+s t) : TightFloor f G b := by
  obtain ⟨p,hp,hb⟩ := h.minorant
  have hm := ((hr.mono_left Average.minima_top).mul h.limit).add
    (hs.mono_left Average.minima_top)
  have hx := (hr.mul hp).add hs
  rw [one_mul,add_zero] at hm hx
  refine ⟨h.recurrent,hm.congr' ((he.mono fun _ ht => ht.symm).filter_mono Average.minima_top),_,hx,?_⟩
  filter_upwards [hb,he,hr.eventually (lt_mem_nhds zero_lt_one)] with t ht he hu
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_left ht hu.le) le_rfl

def finitePart (q b : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  t*(t^4 * lengthAt f t-b) + 4*q*b*log t

lemma split_log (b q t r : ℝ) (hu : 0 < t+q*log t) :
    let u := t+q*log t
    let v := t/u
    t*(t^4*r-b)+4*q*b*log t =
      v^5*(u*(u^4*r-b)) + q^2*b*(log t^2/u)*(4+3*v+2*v^2+v^3) := by
  let u := t+q*log t
  let v := t/u
  have hp : 0 < u := hu
  have hv : v*u=t := div_mul_cancel₀ _ hp.ne'
  have hx : u*(1-v)=q*log t := by
    rw [mul_one_sub,mul_comm u v,hv]
    unfold u
    ring
  change t*(t^4*r-b)+4*q*b*log t = v^5*(u*(u^4*r-b)) +
    q^2*b*(log t^2/u)*(4+3*v+2*v^2+v^3)
  have hw : q^2*b*(log t^2/u)=u*b*(1-v)^2 := by
    rw [←mul_div_assoc,show q^2*b*log t^2=(q*log t)^2*b by ring,←hx]
    field_simp
  rw [hw,show 4*q*b*log t=4*b*(q*log t) by ring,←hx,←hv]
  ring

theorem TightFloor.read (h : TightFloor f (excess M f W b) c) :
    TightFloor f (finitePart (shift M W) b f) c := by
  have hr := clock_ratio M W
  have h₁ := hr.pow 5
  rw [one_pow] at h₁
  have hh : Tendsto (fun t : ℝ => log t^2/t) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hu : Tendsto (fun t => log t^2/epoch M W t) atTop (𝓝 0) := by
    have hd := hh.mul hr
    rw [zero_mul] at hd
    apply hd.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [←mul_div_assoc,div_mul_cancel₀ _ ht.ne']
  have hv := (((hr.const_mul 3).const_add 4).add ((hr.pow 2).const_mul 2)).add (hr.pow 3)
  have hs := (hu.const_mul (shift M W^2*b)).mul hv
  rw [mul_zero,zero_mul] at hs
  apply h.affine h₁ hs
  filter_upwards [(epoch_top M W).eventually (eventually_gt_atTop (0:ℝ))] with t ht
  exact split_log b (shift M W) t (lengthAt f t) ht

end Tidal.LongRange

end ThreeBody.Space
