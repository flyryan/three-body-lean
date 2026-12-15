module

public import ThreeBody.SpaceFlyoutCoulombAxial

/-! # A perpendicular escape with equal inner masses is exactly isosceles -/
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
open RadialPhase (lenz reaction response Leg Close instant)
open Scattering (Decay Tracks)
open Flyout (left right)
open Average (secant)
variable {l : Filter ℝ} {k : ℝ}

open Asymptotics
variable {p q m : ℝ → ℝ} {F H : ℝ → E}

variable (g : Frame M f)

def normalPart (d : E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ⟪y,d⟫ • d
      map_add' := fun x y => by rw [inner_add_left,add_smul]
      map_smul' := fun c y => by rw [real_inner_smul_left,smul_smul];rfl }

lemma normalPart_apply (d y : E) : normalPart d y = ⟪y,d⟫ • d := rfl

lemma Frame.normal_dot :
    (fun t => ⟪jacobi M f t,g.d⟫) =O[atTop] defect g (normalPart g.d) := by
  have hh := (g.y_control (normalPart g.d)).norm_left
  apply IsBigO.of_norm_left
  refine hh.congr' ?_ EventuallyEq.rfl
  filter_upwards with t
  rw [normalPart_apply,norm_smul,g.unit,mul_one]

lemma Frame.normal_signal (he : M.m₂ = M.m₃) :
    signal g =O[atTop] defect g (normalPart g.d) := by
  have hh := bound_inner (bounded_tendsto g.travels) (g.sideways_control (normalPart g.d))
  simp only [one_mul] at hh
  have hi := bound_shrink (bound_shrink g.normal_dot g.reciprocal)
    (bounded_decay g.distances)
  refine (hh.add hi).congr' ?_ EventuallyEq.rfl
  filter_upwards with t
  rw [signal,projection,bias,(imbalance M).mpr he,sub_self,zero_div,zero_mul,add_zero,
    sideways,inner_sub_right,real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,
    smul_eq_mul,smul_eq_mul]
  change _ = _ * ⟪jacobi M f t,pair (f t)⟫
  ring

lemma Frame.normal_spin (he : M.m₂ = M.m₃) :
    TorqueControl g (normalPart g.d) := by
  apply g.torque_test
  exact (g.normal_signal he).smul g.lever_length

lemma Frame.normal_load (he : M.m₂ = M.m₃) :
    ExteriorControl g (normalPart g.d) := by
  apply g.exterior_test
  have h := ((normalPart g.d).isBigO_comp (fun t => pair (f t)) atTop).trans
    (bounded_decay g.pair_bound)
  exact bound_smooth h (g.load_test _ (g.normal_signal he))

theorem Frame.normal_plane (he : M.m₂ = M.m₃) (hw : ⟪g.W,g.d⟫ = 0)
    (hb : ⟪g.B,g.d⟫ = 0) :
    ∀ᶠ t in atTop, pair (f t) = lengthAt f t • g.d ∧ ⟪jacobi M f t,g.d⟫ = 0 := by
  have hh := g.rigid (normalPart g.d) (by rw [normalPart_apply,hw,zero_smul])
    (by rw [normalPart_apply,hb,zero_smul]) (g.normal_spin he) (g.normal_load he)
  filter_upwards [hh] with t ht
  have hz := congrArg norm ht.2
  rw [normalPart_apply,norm_smul,g.unit,mul_one,norm_zero] at hz
  exact ⟨ht.1,norm_eq_zero.mp hz⟩

end Tidal.LongRange

end ThreeBody.Space
