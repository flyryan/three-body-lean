module

public import ThreeBody.SpaceFlyoutCoulombPass

/-! # Explicit eighth-power coefficient at the balancing offset -/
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

def amp₄ (M : Masses) (a : ℝ) (W : E) :=
  (105/128)*M.G*M.m₁*shift M W*a^3*(left M-right M)/‖W‖^5

def depth₈ (M : Masses) (a : ℝ) (W : E) :=
  (amp₄ M a W*‖W‖)^2/(2*gm M)

lemma fourth_eq (g : Frame M f) (hz : projected M g.axis g.B g.d = 0) :
    fourth g = amp₄ M g.axis g.W • moment g.d g.W := by
  have hd : drop g = -(7/8)*(right M-left M)*g.axis := by
    unfold drop
    unfold projected at hz
    linarith
  rw [fourth,recoil,hd,mainArm,smul_smul,amp₄]
  congr 1
  have := g.speed
  field_simp
  ring

lemma depth₈_eq (M : Masses) (a : ℝ) (ho : ⟪W,d⟫ = 0) (hd : ‖d‖ = 1) :
    ‖amp₄ M a W • moment d W‖^2/(2*gm M) = depth₈ M a W := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,moment_norm,hd,real_inner_comm W d,ho,
    depth₈,mul_pow]
  ring

lemma imbalance (M : Masses) : left M = right M ↔ M.m₂ = M.m₃ := by
  exact div_left_inj₀ (add_pos M.h₂ M.h₃).ne'

theorem depth₈_pos (M : Masses) (ha : 0 < a) (hw : 0 < ‖W‖) :
    0 < depth₈ M a W ↔ M.m₂ ≠ M.m₃ := by
  rw [depth₈,div_pos_iff_of_pos_right (mul_pos two_pos (gm_pos M)),sq_pos_iff]
  have hs := shift_pos M hw
  norm_num [amp₄,div_eq_zero_iff,hw.ne',ha.ne',hs.ne',M.grav.ne',M.h₁.ne',
    sub_eq_zero,imbalance]

end Tidal.LongRange

end ThreeBody.Space
