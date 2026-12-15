module

public import ThreeBody.SpaceFlyoutShootLimit
public import ThreeBody.SpaceFlyoutAxis

/-! # Reflection keeps the signed angular momentum scalar at every encounter -/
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
def mirror : E →ₗᵢ[ℝ] E where
  toFun x := !₂[x 0,x 1,-x 2]
  map_add' x y := by ext i; fin_cases i <;> simp; ac_rfl
  map_smul' a x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [norm3]

def planar (P : Triple3) : Prop := Ejection.Frame.send mirror P = P

lemma pair_planar (h : planar P) : pair P 2 = 0 := by
  have hh := congrArg (fun Z => pair Z 2) h
  simp [Ejection.Frame.send,mirror,pair] at hh ⊢
  linarith

lemma plane_preserved (H : MaximalFlight M Q V D f) (hq : planar Q) (hv : planar V)
    (ht : t ∈ D) : planar (f t) := by
  have h := Ejection.Frame.flight mirror H.flight
  have hh := Ejection.Frame.three_rate mirror H.velocity
  rw [show Ejection.Frame.send _ _ = V from hv] at hh
  exact ((H.longest _ _ _ h (by rw [H.position];exact hq) hh).2 ht).symm

lemma velocity_planar (H : MaximalFlight M Q V D f) (hq : planar Q) (hv : planar V)
    (ht : t ∈ D) : planar (deriv f t) := by
  by_cases hd : DifferentiableAt ℝ f t
  · have he : (fun s => Ejection.Frame.send mirror (f s)) =ᶠ[𝓝 t] f :=
      (eventually_mem_set.mpr (H.flight.isOpen.mem_nhds ht)).mono fun _ hs => plane_preserved H hq hv hs
    exact (Ejection.Frame.three_rate mirror hd.hasDerivAt).deriv.symm.trans he.deriv_eq
  rw [deriv_zero_of_not_differentiableAt hd]
  simp [planar,Ejection.Frame.send]

def signed (f : ℝ → Triple3) (t : ℝ) : ℝ := BoundedPair.turn f t 2

lemma turn_axis (H : MaximalFlight M Q V D f) (hq : planar Q) (hv : planar V)
    (ht : t ∈ D) : BoundedPair.turn f t = !₂[0,0,signed f t] := by
  have hp := pair_planar (plane_preserved H hq hv ht)
  have hu := pair_planar (velocity_planar H hq hv ht)
  ext i; fin_cases i <;> simp [signed,BoundedPair.turn,spin,moment,hp,hu]

lemma turn_norm (H : MaximalFlight M Q V D f) (hq : planar Q) (hv : planar V)
    (ht : t ∈ D) : ‖BoundedPair.turn f t‖ = |signed f t| := by
  rw [turn_axis H hq hv ht]
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  simp [norm3]

lemma proj_cont (i : Fin 3) : Continuous (fun x : E => x i) :=
  (EuclideanSpace.proj i).continuous

lemma planar_limit (H : MaximalFlight M Q V D f) (hq : planar Q) (hv : planar V)
    (hf : Ici 0 ⊆ D) (hi : Tendsto (BoundedPair.turn f) atTop (𝓝 w))
    (hw : w 2 = 0) : w = 0 := by
  have hn := hi.norm
  have hl := ((proj_cont 2).tendsto w).comp hi
  rw [hw] at hl
  have hu : Tendsto (fun t => ‖BoundedPair.turn f t‖) atTop (𝓝 0) := by
    simpa using (show Tendsto (fun t => ‖BoundedPair.turn f t‖) atTop (𝓝 |(0:ℝ)|)
      from hl.abs.congr' ((eventually_ge_atTop 0).mono fun _ ht => (turn_norm H hq hv (hf ht)).symm))
  exact norm_eq_zero.mp (tendsto_nhds_unique hn hu)

end Shooting
end Tidal

end ThreeBody.Space
