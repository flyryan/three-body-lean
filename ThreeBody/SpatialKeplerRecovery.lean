module

public import ThreeBody.SpatialKeplerPhase

/-! # Recovering relative coordinates from the rotating frame -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

lemma BoundState.recover (h : BoundState k x y) :
    (k/root k x y ^ 2) • ((1-eccC k x y) • axisU k x y + eccS k x y • axisV k x y) = x ∧
    root k x y • ((1-eccC k x y)⁻¹ • axisV k x y) = y := by
  have hk := h.gravity
  have hr := h.pos
  have hp := h.positive
  rw [eccC,sub_sub_cancel]
  constructor <;> ext i <;>
    simp only [eccS,axisU,axisV,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul] <;>
    field_simp
  ring

variable {X : Type} [NormedAddCommGroup X] {F G : ℝ → X} {A B : ℝ → ℝ}

lemma Tracks.bound_right (h : Tracks n F G) (b : Decay 0 F) : Decay 0 G :=
  (b.sub h.error.bound).eq (Eventually.of_forall fun _ => sub_sub_cancel _ _)

lemma Tracks.reciprocal (h : Tracks n A B) (hn : n ≠ 0) (ha : 0 < a)
    (hb : ∀ᶠ t in atTop, a ≤ B t) :
    Tracks n (fun t => (A t)⁻¹) (fun t => (B t)⁻¹) := by
  have hj : 0 < a/2 := by positivity
  have hs : a/2 ≤ a := by linarith only [ha]
  refine h.inv hj ?_ (hb.mono fun _ hb => hs.trans hb)
  filter_upwards [hb,(h.symm.error.limit hn).eventually (gt_mem_nhds hj)] with t ht hk
  linarith only [ht,hk]

lemma Tracks.ratio (h : Tracks n A (fun _ => a)) (hn : n ≠ 0)
    (ha : 0 < a) (k : ℝ) : Tracks n (fun t => k/(A t)^2) (fun _ => k/a^2) := by
  have hx := h.reciprocal hn ha (Eventually.of_forall fun _ => le_rfl)
  have hb := Decay.tendsto_bound (hx.limit hn)
  simpa only [smul_eq_mul,div_eq_mul_inv,inv_pow,sq,mul_inv] using
    (hx.mul hx hb (fixed a⁻¹)).const_smul k

end Tidal.Scattering

end ThreeBody.Space
