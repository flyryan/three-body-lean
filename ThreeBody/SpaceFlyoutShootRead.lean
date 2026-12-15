module

public import ThreeBody.SpaceFlyoutShootLaunch

/-! # Continuous spin readings at fixed regularized times -/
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
lemma continuous_moment : Continuous (fun q : E × E => moment q.1 q.2) := by
  have h : Continuous (fun q : E × E => fun i : Fin 3 => moment q.1 q.2 i) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [moment] <;> fun_prop
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp h

def reading (M : Masses) (p : Phase) := moment (pair (pos M p)) (pair (vel M p))

lemma reading_cont {p : Phase} (M : Masses) (hv : 0 < vol p) :
    ContinuousAt (reading M) p :=
  continuous_moment.continuousAt.comp
    ((pair_cont.comp (pos_continuous M)).continuousAt.prodMk_nhds
      (pair_cont.continuousAt.comp (vel_continuous M hv)))

lemma pair_shift (q : Triple3) (x : E) : pair (shiftBy x q) = pair q := by
  simp [shiftBy,pair,diag]

namespace Launch
variable (g : Launch M Q Vf)

lemma read (u : ℝ) (h : Clear (g.state u) s) :
    BoundedPair.turn (g.orbitAt u) (g.time u s) = reading M (g.state u s) := by
  have hr := (g.starts u).motion
  have ha : g.time u s ∈ g.live u := ⟨s,rfl⟩
  have hh : Sundman.ordinary (g.orbitAt u (g.time u s)) := by
    rw [orbitAt,solution,path,shift_ordinary,time,family,hr.point s]
    exact ((hr.valid s).ordinary).mpr h
  have hd : deriv (g.orbitAt u) (g.time u s) =
      velocity M (family M Q Vf u) (g.state u) (M.center (Vf u)) (g.time u s) :=
    (hr.newton ha hh).1.deriv
  rw [BoundedPair.turn,spin,hd,velocity,pair_shift,orbitAt,solution,path,pair_shift,time,family,hr.point,
    (hr.sync s).2,reading]

lemma late_read (u : ℝ) (h : Ici 0 ⊆ g.live u) (T : ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ T < g.time u s ∧ Clear (g.state u) s := by
  obtain ⟨s,hs⟩ := h (show max T 0 ∈ Ici (0:ℝ) from le_max_right _ _)
  unfold family at hs
  have hr := (g.starts u).motion
  have ht : 0 ≤ s := hr.increasing.le_iff_le.mp (by rw [clock_zero,hs];exact le_max_right _ _)
  have hn : ∀ᶠ t in 𝓝[>] s, Clear (g.state u) t := (nhdsGT_le_nhdsNE s) (hr.clear s)
  obtain ⟨t,ho,hu⟩ := (hn.and self_mem_nhdsWithin).exists
  have hp : s < t := hu
  exact ⟨t,ht.trans hp.le,(le_max_left _ _).trans_lt (hs ▸ hr.increasing hp),ho⟩

end Launch

end Shooting
end Tidal

end ThreeBody.Space
