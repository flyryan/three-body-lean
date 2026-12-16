module

public import ThreeBody.SpatialSweepRatio

/-! # When order 15 already determines the entire orbit -/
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
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}


namespace Double

/-- Use the cusp and the known ratio to align units and labels.
A changing squared cosine excludes both fixed-mass order-15 ties. -/
lemma lift_sweep (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (j : Sight M (M.energyOf P V) D f t d) (k : Sight N (N.energyOf Q W) F g t w)
    (hr : Guard M P V f t (N.energyOf Q W) (spinSquare N Q W))
    (h : Jet 15 (inertiaAt M f) t (inertiaAt N g) t)
    (he : ratioOf M=ratioOf N) (hv : j.cell.turn≠0) :
    Jet 16 (inertiaAt M f) t (inertiaAt N g) t := by
  obtain ⟨r,B,u,hb,hg,L,hu,hi⟩ := Scale.ambiguity K (regular_launch K) M.grav
  have hf : inertiaAt N g =ᶠ[𝓝 t] inertiaAt B u := by
    filter_upwards [L.flight.isOpen.mem_nhds k.here] with z hz
    exact hi hz
  have hj : Jet 15 (inertiaAt M f) t (inertiaAt B u) t :=
    fun i hl => (h i hl).trans (jet_of_near hf 15 i hl)
  have h₀ : (u t).2.1=(u t).2.2 := by
    rw [hu t k.here,Scale.triple]
    exact congrArg (r • ·) k.same
  obtain ⟨d',k'⟩ := (Site.mk L.flight k.here (collision_gap h₀)).sight
  rw [←hb.energy Q W,←spin_scale hb Q W] at hr
  obtain ⟨ho,hh⟩ := mass_list H L j k' hr (hj.mono (by decide))
    (he.trans (Ambiguous.preserve hb).symm) hg.symm
  have step {A : Masses} {P' V' : Triple3} {v : ℝ → Triple3}
      (hd : Renamed B (r • Q) (r • W) u A P' V' v)
      (hm : M=A) : Jet 16 (inertiaAt M f) t (inertiaAt B u) t := by
    subst A
    rw [hd.inertia] at hj ⊢
    have hv' := hd.maximal L
    have ht := (fifteen_orbit H hv' (hd.energy.symm.trans hh) j (j.no_last hv)).mp ⟨k.here,hj⟩
    exact (chart_record (ht.record H hv') H j.here 16).2
  have hB : Renamed B (r • Q) (r • W) u B
      (r • Q) (r • W) u := Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
  have hs : Jet 16 (inertiaAt M f) t (inertiaAt B u) t :=
    ho.elim (step hB) (step hB.transpose)
  exact fun i hl => (hs i hl).trans (jet_of_near hf.symm 16 i hl)

end Double

end ThreeBody.Space.Tidal.LongRange.Impact
