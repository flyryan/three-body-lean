module

public import ThreeBody.SpatialOutside
public import ThreeBody.SpaceSymmetry
public import ThreeBody.Sundman

/-! # Physical time and Newton’s equations at every ordinary state -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

def place (M : Masses) (e : ℝ) (z : ℝ → Phase) (t : ℝ) := pos M (z (inverse M e z t))
def speed (M : Masses) (e : ℝ) (z : ℝ → Phase) (t : ℝ) := vel M (z (inverse M e z t))

lemma at_zero (M : Masses) (e : ℝ) (z : ℝ → Phase) : 0 ∈ lifetime M e z :=
  ⟨0,clock_zero _ _ _⟩

namespace Run
variable (H : Run M e z)
include H

lemma sync (s : ℝ) :
    place M e z (clock M e z s) = pos M (z s) ∧ speed M e z (clock M e z s) = vel M (z s) := by
  rw [place,speed,H.back]; exact ⟨rfl,rfl⟩

lemma place_cont (ht : t ∈ lifetime M e z) : ContinuousAt (place M e z) t :=
  (pos_continuous M).continuousAt.comp (H.full.cont.continuousAt.comp (H.inverse_cont ht))

lemma ordinary (t : ℝ) : Sundman.ordinary (place M e z t) ↔ Clear z (inverse M e z t) :=
  (H.valid _).ordinary

lemma speed_cont (ht : t ∈ lifetime M e z) (hc : Sundman.ordinary (place M e z t)) :
    ContinuousAt (speed M e z) t :=
  by
    have he := (vel_continuous M ((H.ordinary t).mp hc)).comp H.full.cont.continuousAt
    exact he.comp (H.inverse_cont ht)

lemma raw (t : ℝ) : HasDerivAt z (β M e (z t) • field M e (z t)) t := (H.full t).2

lemma position_rate (t : ℝ) : HasDerivAt (fun s => pos M (z s))
    (tick M e (z t) • vel M (z t)) t := pos_rate (H.raw t)

theorem physical (ht : t ∈ lifetime M e z) (hc : Sundman.ordinary (place M e z t)) :
    HasDerivAt (place M e z) (speed M e z t) t ∧
    HasDerivAt (speed M e z) (M.accel (place M e z t)) t := by
  have hv := (H.ordinary t).mp hc
  have hi := H.inverse_deriv ht hv
  have hn := ((tick_pos M e _).mpr hv).ne'
  have h₁ := (H.position_rate _).scomp t hi
  have h₂ : HasDerivAt (fun s => vel M (z s))
      (tick M e (z (inverse M e z t)) • M.accel (place M e z t)) (inverse M e z t) :=
    (H.valid _).vel_deriv hv (H.raw _)
  have h₃ := h₂.scomp t hi
  rw [inv_smul_smul₀ hn] at h₁ h₃
  exact ⟨h₁,h₃⟩

theorem energy (hc : Sundman.ordinary (place M e z t)) :
    M.energyOf (place M e z t) (speed M e z t) = e :=
  (H.valid _).energyOf ((H.ordinary t).mp hc)

lemma positive (t : ℝ) : 0 < M.spread (place M e z t) :=
  (H.valid _).spread (H.full _).1

lemma equations {F : Gaps} (hf : M.Represents F) (ht : t ∈ lifetime M e z)
    (hg : Sundman.ordinary (place M e z t)) :
    Dynamics F.frame 0 1 (massColumns F (place M e z) (speed M e z)) t := by
  have hv := F.project_deriv (H.physical ht hg).1
  have ha := F.project_deriv (H.physical ht hg).2
  rw [M.project_accel hf] at ha
  refine ⟨Variational.safe_zero (Sundman.regular_columns F hg),hv.fst,hv.snd,?_,?_⟩
  · rw [F.frame.matrix_zero]
    exact ha.fst
  rw [F.frame.matrix_zero]
  exact ha.snd

end Run

end ThreeBody.Space
