module

public import ThreeBody.SpaceFlyoutCoulombSmooth

/-! # Linear response of the regular inverse-cube secant -/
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
lemma secant_rate {u v : ℝ → ℝ} (ha : 0 < a) (hu : u 0 = a) (hv : v 0 = a)
    (h : HasDerivAt u b 0) (g : HasDerivAt v c 0) :
    HasDerivAt (fun t => Average.secant (u t) (v t)) (-15*(b+c)/(4*a^6)) 0 := by
  have hd := (((h.pow 2).add (h.mul g)).add (g.pow 2)).div
    (((h.add g).mul (h.pow 3)).mul (g.pow 3)) (by
      simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply,hu,hv]
      positivity)
  convert! hd using 1
  simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply,hu,hv,Nat.cast_ofNat]
  have hp := add_pos ha ha
  field_simp
  ring

lemma edges_rate (hw : 0 < ‖W‖) (hu : U+L=(2:ℝ) • B) :
    HasDerivAt (fun s : ℝ => Average.secant ‖W+s • U‖ ‖W+s • L‖)
      (-15*⟪W,B⟫/(2*‖W‖^7)) 0 := by
  have hd := secant_rate hw (by simp) (by simp) (radius_rate hw U) (radius_rate hw L)
  convert! hd using 1
  rw [←add_div,←inner_add_right,hu,real_inner_smul_right]
  field_simp
  ring

lemma twist_rate (h : moment x U = moment x B) (W : E) :
    HasDerivAt (fun s : ℝ => moment x (W+s • U)) (moment x B) 0 := by
  have he : (fun s : ℝ => moment x (W+s • U)) =
      fun s : ℝ => moment x W + s • moment x U := by
    ext t i
    fin_cases i <;> simp [moment] <;> ring
  rw [he,←h]
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (moment x U)).const_add (moment x W)

lemma projection_rate (h : U+L=(2:ℝ) • B) (W x : E) :
    HasDerivAt (fun s : ℝ => ⟪W+s • U+(W+s • L),x⟫) (2*⟪B,x⟫) 0 := by
  have he : (fun s : ℝ => ⟪W+s • U+(W+s • L),x⟫) =
      fun s : ℝ => ⟪W+W,x⟫ + s*(2*⟪B,x⟫) := by
    funext s
    rw [add_add_add_comm,←smul_add,h,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rw [he]
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (2*⟪B,x⟫)).const_add ⟪W+W,x⟫

end Tidal.LongRange

end ThreeBody.Space
