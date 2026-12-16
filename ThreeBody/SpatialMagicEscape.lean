module

public import ThreeBody.SpatialMagicOrder

/-! # Ambiguous first collisions under strict escape and sign conditions -/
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

open Ambiguous
open Ejection.Line (pt)
variable {q p' u' v' : ℝ}


namespace Magic

lemma escape_data (j : Arrival M e a t P V D f) (h : Pay M a e) :
    Outcome D f ∧ deriv (inertiaAt M f) t > 0 ∧
      Decisive (inertiaAt M f) t (signature M) (Impact.internal M (M.energyOf P V) f t)
        (√(marker M)) (spinSquare M P V) := by
  have hi := h.barrier j.sight j.place j.rate
  have he := contact_budget j.sight.toSite hi.band (by
    have hb : 0 < Endpoint.pairProduct M/(Ambiguous.radius M/2) := fee_pos M
    linarith only [hi.binding,hb])
  refine ⟨hi.outcome (j.total ▸ Ejection.journey j.maximal) j.sight.here,?_,Or.inl ?_⟩
  · rw [(data j).2.1]
    exact mul_pos two_pos h.out
  rw [j.total,(data j).2.2.2,(data j).1]
  linarith only [he]

structure Strong (M N : Masses) (e a t : ℝ) (P V Q W : Triple3)
    (D F : Set ℝ) (f g : ℝ → Triple3) : Prop extends Joined M N e a t P V Q W D F f g where
  scale : DifferentMasses M N
  motion : Outcome D f ∧ Outcome F g
  moving : 0 < deriv (inertiaAt M f) t ∧ 0 < deriv (inertiaAt N g) t
  pass₁ : Decisive (inertiaAt M f) t (signature M) (Impact.internal M (M.energyOf P V) f t)
    (√(marker M)) (spinSquare M P V)
  pass₂ : Decisive (inertiaAt N g) t (signature N) (Impact.internal N (N.energyOf Q W) g t)
    (√(marker N)) (spinSquare N Q W)

lemma Twins.strong (h : Twins r s v q M N) (hz : test r=0) (hu : r<2)
    (hm : Pay M a e) (hn : Pay N a e) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V Q W D F f g, Strong M N e a t P V Q W D F f g := by
  filter_upwards [h.launch hz e a] with t ht
  obtain ⟨P,V,Q,W,D,F,f,g,j⟩ := ht
  obtain ⟨ha,hb,hc⟩ := escape_data j.one hm
  obtain ⟨hd,he,hf⟩ := escape_data j.two hn
  exact ⟨P,V,Q,W,D,F,f,g,j,h.mass_proportions hu,⟨ha,hd⟩,⟨hb,he⟩,hc,hf⟩

theorem family :
    ∃ r s v q M N, r∈Ioo lo hi ∧ test r=0 ∧ Twins r s v q M N ∧
      DifferentMasses M N ∧ (∀ e a : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
        ∃ P V Q W D F f g, Joined M N e a t P V Q W D F f g) ∧
      ∃ e a : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V Q W D F f g, Strong M N e a t P V Q W D F f g := by
  obtain ⟨r,s,v,q,h,hh,hz⟩ := curve_zero
  obtain ⟨M,N,hm⟩ := h.masses
  obtain ⟨a,e,ha,hb⟩ := joint M N
  have hr := hh.2.trans (by norm_num [hi] : hi<2)
  exact ⟨r,s,v,q,M,N,hh,hz,hm,hm.mass_proportions hr,hm.launch hz,e,a,hm.strong hz hr ha hb⟩

end Magic

end ThreeBody.Space.Tidal.LongRange.Impact
