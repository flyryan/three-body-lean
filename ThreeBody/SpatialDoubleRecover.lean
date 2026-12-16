module

public import ThreeBody.SpatialDoubleMeasurement

/-! # One ratio allows only one orbit at order sixteen -/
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
variable {l v z : ℝ}

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}


namespace Double

lemma reconstruct (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (j : Sight M (M.energyOf P V) D f t d) (k : Sight N (N.energyOf Q W) F g t w)
    (hr : Guard M P V f t (N.energyOf Q W) (spinSquare N Q W))
    (h : Jet 16 (inertiaAt M f) t (inertiaAt N g) t)
    (he : ratioOf M=ratioOf N) (hg : M.G=N.G) :
    Reconstruction M N Q W D F f g Eq := by
  obtain ⟨ho,hv⟩ := mass_list H K j k hr (h.mono (by decide)) he hg
  have hh {B : Masses} {U R : Triple3} {u : ℝ → Triple3} (hb : Renamed N Q W g B U R u)
      (hu : lengthAt u t=0) (hm : M=B) : Reconstruction M N Q W D F f g Eq := by
    subst B
    have hB := hb.maximal K
    obtain ⟨w',k'⟩ := (Site.mk hB.flight k.here hu).sight
    have hψ := hb.energy.symm.trans hv
    have hc := complete hB
    rw [hψ] at k' hc
    rw [hb.inertia] at h
    have ha := recordAt H (regular_launch H) j.here
    have hd := recordAt hB (regular_launch hB) k.here
    exact hb.reconstruct K (s:=t) (t:=t) rfl ((h.twin ha hd j k').resolve (complete H) hc)
  have hN : Renamed N Q W g N Q W g := Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
  rcases ho with ho|ho
  · exact hh hN k.zero ho
  exact hh hN.transpose (by rw [swap_norm,k.zero]) ho

lemma recover (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (j : Sight M (M.energyOf P V) D f t d) (k : Sight N (N.energyOf Q W) F g t w)
    (hr : Guard M P V f t (N.energyOf Q W) (spinSquare N Q W))
    (h : Jet 16 (inertiaAt M f) t (inertiaAt N g) t)
    (he : ratioOf M=ratioOf N) : SameStart M N P V Q W := by
  obtain ⟨r,B,u,hb,hg,L,hu,hi⟩ := Scale.ambiguity K (regular_launch K) M.grav
  have hf : inertiaAt N g =ᶠ[𝓝 t] inertiaAt B u := by
    filter_upwards [L.flight.isOpen.mem_nhds k.here] with z hz
    exact hi hz
  have hj : Jet 16 (inertiaAt M f) t (inertiaAt B u) t :=
    fun i hl => (h i hl).trans (jet_of_near hf 16 i hl)
  have h₀ : (u t).2.1=(u t).2.2 := by
    rw [hu t k.here,Scale.triple]
    exact congrArg (r • ·) k.same
  obtain ⟨d',k'⟩ := (Site.mk L.flight k.here (collision_gap h₀)).sight
  rw [←hb.energy Q W,←spin_scale hb Q W] at hr
  exact (reconstruct H L j k' hr hj (he.trans (Ambiguous.preserve hb).symm) hg.symm).synced H hb

end Double

end ThreeBody.Space.Tidal.LongRange.Impact
