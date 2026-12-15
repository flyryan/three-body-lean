module

public import ThreeBody.SpaceFlyoutShootTarget
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Two real shooting parameters via a continuous logarithm -/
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
open Metric

def traceCircle (r t : ℝ) := (r:ℂ) * Complex.exp ((t:ℂ) * Complex.I)

lemma trace_norm (hr : 0 < r) (t : ℝ) : ‖traceCircle r t‖ = r := by
  rw [traceCircle,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,
    Real.norm_of_nonneg hr.le,mul_one]

lemma no_log_circle {F : ℂ → ℂ} (h : Continuous (fun t => F (traceCircle r t)))
    (he : ∀ t, Complex.exp (F (traceCircle r t)) = traceCircle r t) : False := by
  let g := fun t : ℝ => F (traceCircle r t) - (t:ℂ)*Complex.I
  have hc : Continuous g := h.sub (Complex.continuous_ofReal.mul continuous_const)
  have hh (t : ℝ) : Complex.exp (g t) = (r:ℂ) := by
    unfold g
    rw [Complex.exp_sub,he,traceCircle,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have hy := Complex.isCoveringMap_exp.const_of_comp hc
    (fun a b => Subtype.ext ((hh a).trans (hh b).symm)) (2*π) 0
  have hx : traceCircle r (2*π) = traceCircle r 0 := by
    simp [traceCircle,Complex.exp_two_pi_mul_I]
  change F (traceCircle r (2*π)) - ((2*π:ℝ):ℂ) * Complex.I =
    F (traceCircle r 0) - ((0:ℝ):ℂ)*Complex.I at hy
  rw [hx,Complex.ofReal_zero,zero_mul,sub_zero] at hy
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos two_pos pi_pos).ne')
    Complex.I_ne_zero) (sub_eq_self.mp hy)

/-- An open-disk shooting theorem in two real coordinates. Closeness
to the identity is tested only on a smaller circle. -/
theorem disk_target {F : ℂ → ℂ} (hr : 0 < r) (hR : r < b)
    (hc : ContinuousOn F (ball 0 b))
    (he : ∀ z, ‖z‖ = r → ‖F z-z‖ < r) : ∃ z : ℂ, ‖z‖ < b ∧ F z = 0 := by
  by_contra hn
  have h₀ : 0 ∉ F '' ball 0 b :=
    fun ⟨z,hz,hf⟩ => hn ⟨z,mem_ball_zero_iff.mp hz,hf⟩
  have := (convex_ball (0:ℂ) b).contractibleSpace
    (nonempty_ball.mpr (hr.trans hR))
  obtain ⟨l,hl,heq⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (SimplyConnectedSpace.ofContractible _) isOpen_ball hc h₀
  have hz (t : ℝ) : traceCircle r t ∈ ball (0:ℂ) b :=
    mem_ball_zero_iff.mpr ((trace_norm hr t).trans_lt hR)
  have hnz (t : ℝ) : traceCircle r t ≠ 0 :=
    norm_pos_iff.mp ((trace_norm hr t).symm ▸ hr)
  have hF (t : ℝ) : F (traceCircle r t) ≠ 0 :=
    fun hu => h₀ ⟨_,hz t,hu⟩
  have hq (t : ℝ) : F (traceCircle r t) / traceCircle r t ∈ Complex.slitPlane := by
    have hx : ‖(F (traceCircle r t)-traceCircle r t)/traceCircle r t‖ < 1 := by
      rw [norm_div,trace_norm hr,div_lt_iff₀ hr,one_mul]
      exact he _ (trace_norm hr t)
    simpa [sub_div,div_self (hnz t)] using Complex.mem_slitPlane_of_norm_lt_one hx
  have ht : Continuous (traceCircle r) := by unfold traceCircle;fun_prop
  apply no_log_circle (F:=fun z => l z - Complex.log (F z / z)) (r:=r)
  · apply (hl.comp_continuous ht hz).sub
    apply continuous_iff_continuousAt.mpr
    exact fun t => (continuousAt_clog (hq t)).comp (f := fun x => F (traceCircle r x) / traceCircle r x)
      (((hc.comp_continuous ht hz).div ht hnz).continuousAt)
  intro t
  rw [Complex.exp_sub,Complex.exp_log (div_ne_zero (hF t) (hnz t)),
    show Complex.exp (l (traceCircle r t)) = F (traceCircle r t) from heq (hz t)]
  field_simp [hF t,hnz t]

end Shooting
end Tidal

end ThreeBody.Space
