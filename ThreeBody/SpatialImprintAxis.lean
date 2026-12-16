module

public import ThreeBody.SpatialImprintBudget

/-! # Every future contact isolates a collinear certified escape with twin partners -/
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

open Ejection.Line (Inline)
open Burrau (pair moment)
local notation "φ" => Ejection.Line.flip
variable {L T : ℝ}

lemma axis_pair (hp : Inline P) : φ (pair P)=pair P := by
  simpa only [pair,Ejection.Frame.send,←map_sub] using congrArg pair hp

lemma axis_offset (hp : Inline P) (M : Masses) : φ (Flyout.offset M P)=Flyout.offset M P := by
  simpa only [Flyout.offset,pair,Ejection.Frame.send,←map_sub,←map_smul] using
    congrArg (Flyout.offset M) hp

lemma axis_tide (j : Sight M (M.energyOf P V) D f s d)
    (H : MaximalFlight M P V D f) (hp : Inline P) (hv : Inline V) :
    aspect (jacobi M f s) d = 2 := by
  have h₀ {t : ℝ} (ht : t ∈ D) := Ejection.Line.fixed H hp hv ht
  have hd : φ d=d := by
    apply tendsto_nhds_unique ((Ejection.Line.flip.continuous.tendsto d).comp j.ray)
    apply j.ray.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (H.flight.isOpen.mem_nhds j.here)] with t ht
    rw [Function.comp_apply,map_smul,axis_pair (h₀ ht)]
  have hy : φ (jacobi M f s)=jacobi M f s := axis_offset (h₀ j.here) M
  apply straight_aspect j.radius_pos j.unit
  rw [Ejection.Line.on_axis hd,Ejection.Line.on_axis hy]
  ext i
  fin_cases i <;> simp [moment,Ejection.Line.pt]

/-- A criterion on the input, with no asymptotic test. If two equal
partners start in line and the launch passes the escape bound, then
every later encounter of the pair is isolating. -/
theorem certified_line (H : MaximalFlight M P V D f)
    (hp : Inline P) (hv : Inline V) (hm : M.m₂=M.m₃)
    (hi : Endpoint.Border M (M.energyOf P V) L f T)
    (ht : T ∈ D) (hs : T < s) (hc : lengthAt f s=0) :
    Isolating M P V D f s := by
  obtain ⟨hd,hl,he⟩ := after_border H hi ht hs hc
  obtain ⟨d,j⟩ := (Site.mk H.flight hd hc).sight
  have ha := axis_tide j H hp hv
  refine ⟨hd,hc,_,_,⟨j.fingerprint H,hl.ne',hm,Or.inl ha,Or.inr ?_⟩,Or.inr ha⟩
  rw [ha]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) he.le

open Endpoint.LimitCase

theorem example_all (H : MaximalFlight system positions velocities D f)
    (hs : 0 < s) (hc : lengthAt f s=0) :
    Isolating system positions velocities D f s :=
  certified_line H aligned.1 aligned.2 rfl (tight H).1 H.flight.origin hs hc

end ThreeBody.Space.Tidal.LongRange.Impact
