module

public import ThreeBody.SpatialEveryRemote

/-! # Thirteen derivatives and nine readings even if the other pair is unknown -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}

lemma Jet.other_contact (h : Jet 4 (inertiaAt M f) s (inertiaAt N g) t)
    (j : Site M e D f s) (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (ht : t∈F) : ¬Sundman.ordinary (g t) := by
  have hi := h.pulse (recordAt H (regular_launch H) j.here)
    (recordAt K (regular_launch K) ht) j.pulse
  obtain ⟨B,_,_,ha⟩ := hi.point K ht
  exact (hit_iff (M:=N)).mpr ⟨_,ha⟩

lemma Site.jet_iff_nine (j : Site M e D f s) (H : MaximalFlight M P V D f)
    (K : MaximalFlight N Q W F g) (ht : t∈F) :
    Jet 13 (inertiaAt M f) s (inertiaAt N g) t ↔
      Nine (inertiaAt M f) s (inertiaAt N g) t := by
  have ha := recordAt H (regular_launch H) j.here
  have hb := recordAt K (regular_launch K) ht
  refine ⟨fun h => ?_,fun h => h.jet ha hb j.pulse⟩
  have hh := (h.mono (by decide : 4≤13)).other_contact j H K ht
  have hf {B : Masses} {U Z : Triple3} {u : ℝ → Triple3}
      (hr : Renamed N Q W g B U Z u) (hc : lengthAt u t=0) :
      Nine (inertiaAt M f) s (inertiaAt N g) t := by
    rw [hr.inertia] at h hb ⊢
    exact h.nine ha hb j (Site.mk (hr.maximal K).flight ht hc)
  rcases (labels_split g t).mp hh with h₁|h₂|h₃
  · exact hf (B:=N) (U:=Q) (Z:=W) (Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl⟩)) h₁
  · exact hf (B:=masses N) (U:=labels Q) (Z:=labels W)
      (Or.inl (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩))) h₂
  exact hf (B:=masses (masses N)) (U:=labels (labels Q)) (Z:=labels (labels W))
    (Or.inl (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩))) h₃

/-- Here the masses and energies on the two sides may differ, and the
two observations can be made at different dates. -/
theorem any_thirteen (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hs : s∈D) (ht : t∈F) (hc : ¬Sundman.ordinary (f s)) :
    Jet 13 (inertiaAt M f) s (inertiaAt N g) t ↔
      Nine (inertiaAt M f) s (inertiaAt N g) t := by
  have hf {B : Masses} {U Z : Triple3} {u : ℝ → Triple3}
      (hr : Renamed M P V f B U Z u) (hh : lengthAt u s=0) :
      Jet 13 (inertiaAt M f) s (inertiaAt N g) t ↔
        Nine (inertiaAt M f) s (inertiaAt N g) t := by
    rw [hr.inertia]
    exact (Site.mk (hr.maximal H).flight hs hh).jet_iff_nine (hr.maximal H) K ht
  rcases (labels_split f s).mp hc with h₁|h₂|h₃
  · exact hf (B:=M) (U:=P) (Z:=V) (Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl⟩)) h₁
  · exact hf (B:=masses M) (U:=labels P) (Z:=labels V)
      (Or.inl (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩))) h₂
  exact hf (B:=masses (masses M)) (U:=labels (labels P)) (Z:=labels (labels V))
    (Or.inl (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩))) h₃

end ThreeBody.Space.Tidal.LongRange.Impact
