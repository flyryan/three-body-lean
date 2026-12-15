module

public import ThreeBody.SpatialKickEnergy

/-! # Preserve all momenta and energy while turning the pair -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Retune
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Trial Outcome)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
variable {M : Masses} {Q V P Z : Triple3} {x y u v w z a b d c : E}
  {p q t s r ε α β : ℝ} {D : Set ℝ} {f : ℝ → Triple3}

/-- The same initial positions and masses are understood throughout. -/
structure Same (M : Masses) (Q V Z : Triple3) : Prop where
  center : M.center Z = M.center V
  linear : M.m₁ • Z.1 + M.m₂ • Z.2.1 + M.m₃ • Z.2.2 =
    M.m₁ • V.1 + M.m₂ • V.2.1 + M.m₃ • V.2.2
  energy : M.energyOf Q Z = M.energyOf Q V
  rotation : total M Q Z = total M Q V
  components : ∀ u w, M.angular Q Z u w = M.angular Q V u w

lemma mirror_same (V : Triple3) (ha : a ≠ 0)
    (h : torque M (pair Q) (Flyout.offset M Q) a b = 0) :
    Same M Q V (mirror M V a b) := by
  have h₁ : M.center (mirror M V a b) = M.center V := shift_center M V _ _
  have h₂ : total M Q (mirror M V a b) = total M Q V := by
    rw [mirror,total_shift,torque_scale,h,smul_zero,add_zero]
  exact ⟨h₁, by rw [←mass_center,←mass_center,h₁],
    by rw [Masses.energyOf,Masses.energyOf,mirror_spread M V ha],h₂,
    fun u w => by rw [angular_vector,angular_vector,h₂]⟩

lemma mirror_move (h : spin Q V = 0) (ha : moment (pair Q) a ≠ 0)
    (hs : mixed M V a b ≠ 0) : spin Q (mirror M V a b) ≠ 0 := by
  have hn : a ≠ 0 := by
    rintro rfl
    exact ha (by simpa using (area_right (pair Q) (pair Q) 0))
  have hc : factor M V a b ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hs)) (cost_positive M hn b).ne'
  rw [spin,mirror,shift_pair,moment_add,area_right,show moment (pair Q) (pair V) = 0 from h,
    zero_add]
  exact smul_ne_zero hc ha

lemma mirror_continuous (M : Masses) (V : Triple3) (ha : a ≠ 0) :
    Continuous (fun w => mirror M V a w) := by
  apply (shift_cont M V).comp (f:=fun w => (factor M V a w • a,factor M V a w • w))
  have hd : Continuous (fun w => factor M V a w) := by
    refine Continuous.div ?_ ?_ (fun w => (cost_positive M ha w).ne')
    · unfold mixed; fun_prop
    · unfold cost; fun_prop
  exact (hd.smul continuous_const).prodMk (hd.smul continuous_id)

end Tidal.Retune

end ThreeBody.Space
