module

public import ThreeBody.SpatialRayEscape

/-! # The eighth measurement is needed even for recurrent escaping motions -/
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
open Flyout (left right innerMass)
open BoundedPair (binding)
open Burrau (pair)
open Ejection.Line (pt)

namespace Fork

open Ejection.Line (Inline)
local notation "φ" => Ejection.Line.flip

/-- A first collision on a line, with future escape and arbitrarily late
recurrences. The ray can be either direction along this line. -/
structure Case (M : Masses) (P V : Triple3) (D : Set ℝ) (f : ℝ → Triple3)
    (t : ℝ) (d : E) : Prop where
  maximal : MaximalFlight M P V D f
  energy : M.energyOf P V=level M
  first : ∀ u ∈ Ico 0 t, u∈D ∧ Sundman.ordinary (f u)
  site : Sight M (level M) D f t d
  axis : jacobi M f t=pt 1
  velocity : deriv (jacobi M f) t=rate M • pt 1
  outcome : Outcome D f
  recurs : Contacts f
  determines : Axial.Allowed M → EightAlone M P V D f t

lemma provide (M : Masses) (hd : ‖d‖=1) (hf : φ d=d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V D f, Case M P V D f t d := by
  filter_upwards [on_line M (level M) (x:=pt 1) (y:=rate M • pt 1)
    (by norm_num) hd (by simp) (by simp) hf] with t h
  obtain ⟨P,V,D,f,H,hp,hv,he,j,hx,hy,hr⟩ := h
  have hi := barrier j hx hy
  have ho := hi.outcome (he ▸ Ejection.journey H) j.here
  refine ⟨P,V,D,f,H,he,hr,j,hx,hy,ho,recurrence H hp hv ho,?_⟩
  intro ha
  rw [←he] at j hi
  exact (event_at_border H hp hv j hi ha).alone H

/-- Both histories come from ordinary initial states. Their first
binary collisions agree in all seven entries, even if masses and energy
are supplied. For an allowed mass triple the eighth entry on either
side identifies that motion among all maximal launches. -/
theorem seven_short (M : Masses) (hm : M.m₂ ≠ M.m₃) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V Q W D F f g,
      Case M P V D f t (pt 1) ∧ Case M Q W F g t (-(pt 1)) ∧
      Matches (inertiaAt M f) t (inertiaAt M g) t ∧
      ¬Eight (inertiaAt M f) t (inertiaAt M g) t ∧
      ¬Signal.SameRecord M M D F f g ∧ ¬SameOrbit M M P V Q W D F f g := by
  have hh : ‖pt 1‖=1 := by norm_num
  filter_upwards [provide M hh (by simp),provide M (d:=-(pt 1)) (by simp [hh]) (by simp)] with t h₁ h₂
  obtain ⟨P,V,D,f,H⟩ := h₁
  obtain ⟨Q,W,F,g,K⟩ := h₂
  have ha := reading H.site H.axis H.velocity
  have hb := reading K.site K.axis K.velocity
  have h₇ : Matches (inertiaAt M f) t (inertiaAt M g) t := by
    refine ⟨_,ha.seven,?_⟩
    rw [even_part M (level M) (show 0 < ‖pt 1‖ by norm_num) _ hh]
    exact hb.seven
  have h₈ := no_eighth H.site K.site hm (H.axis.trans K.axis.symm)
    (by rw [H.axis,real_inner_self_eq_norm_sq,hh];norm_num)
    (by rw [H.axis,Nodal,real_inner_self_eq_norm_sq,hh];norm_num)
  have hc : ¬Signal.SameRecord M M D F f g := fun h =>
    h₈ (H.site.eight_germ (local_record H.maximal h H.site.here).2)
  exact ⟨P,V,Q,W,D,F,f,g,H,K,h₇,h₈,hc,fun h =>
    hc (h.start.record H.maximal K.maximal (regular_launch H.maximal) (regular_launch K.maximal))⟩

end Fork

end ThreeBody.Space.Tidal.LongRange.Impact
