module

public import ThreeBody.SpaceFlyoutQuartic

/-! # The limiting spin distinguishes the two types of bounded binary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
/-- A strictly positive minimum separation is only required late in the motion. -/
def Floor (f : ℝ → Triple3) : Prop :=
  ∃ a, 0 < a ∧ ∀ᶠ t in atTop, a ≤ lengthAt f t

lemma Tail.floor_of_limit (i : Tail M e L D f T v) (H : Flight M e D f)
    {J : E} (h : Tendsto (turn f) atTop (𝓝 J)) (hj : J ≠ 0) : Floor f := by
  have hp := allowance_pos M e i.pos one_pos
  have hJ := norm_pos_iff.mpr hj
  have hh := div_pos hJ two_pos
  refine ⟨(‖J‖/2)^2/allowance M e L 1,div_pos (sq_pos_of_pos hh) hp,?_⟩
  filter_upwards [eventually_ge_atTop T,i.apart_limit.eventually (eventually_ge_atTop 1),
    h.norm.eventually (lt_mem_nhds (_root_.half_lt_self hJ))] with t ht hd hv
  exact (div_le_iff₀ hp).mpr ((pow_le_pow_left₀ hh.le hv.le 2).trans
    (turn_small (H.laws _ (i.future ht)) one_pos hd (i.short t ht).le))

lemma Outcome.floor_iff (i : Outcome D f) :
    Floor f ↔ Detection.Hyperbolic M D f := by
  constructor
  · rintro ⟨a,ha,hb⟩
    obtain ⟨⟨T,c,hc,hd,hg⟩,S,B,_,hr⟩ := i
    have ht : Tendsto (fun t : ℝ => c/2*t) atTop atTop :=
      tendsto_id.const_mul_atTop (div_pos hc two_pos)
    obtain ⟨U,hU⟩ := eventually_atTop.1 ((eventually_ge_atTop T).and
      ((eventually_ge_atTop S).and (hb.and (ht.eventually (eventually_ge_atTop B)))))
    refine ⟨U,a,B,c/2,⟨ha,fun t hu => hd (hU t hu).1,
      fun t hu => ⟨(hU t hu).2.2.1,hr t (hU t hu).2.1⟩⟩,div_pos hc two_pos,?_⟩
    intro t hu
    obtain ⟨hT,hS,_,hB⟩ := hU t hu
    have hq : separation (f t)-rho M f t ≤ B :=
      (abs_le.mp (Ejection.near_pair M _)).2.trans (hr _ hS)
    linarith only [hq,hB,hg t hT]
  rintro ⟨T,a,_,_,h,_⟩
  exact ⟨a,h.lower,(eventually_ge_atTop T).mono fun t ht => (h.pairBounds t ht).1⟩

/-- There are exactly two cases for the late BC distances of a linearly
escaping bounded binary. No positive minimum separation was assumed. -/
theorem Outcome.alternatives (i : Outcome D f) (H : Journey M e D f) :
    ∃ J : E, Tendsto (turn f) atTop (𝓝 J) ∧
      (J ≠ 0 ↔ Detection.Hyperbolic M D f) ∧
      (J ≠ 0 ↔ Floor f) ∧ (J = 0 ↔ SmallVisits f) := by
  obtain ⟨_,_,_,h⟩ := i.tail H
  obtain ⟨J,hJ,_⟩ := h.spin_limit H.toFlight
  have hi : J ≠ 0 → Floor f := h.floor_of_limit H.toFlight hJ
  have hz : J = 0 → SmallVisits f := fun he => h.quartic H.toFlight (he ▸ hJ)
  have hn : Floor f → ¬ SmallVisits f := by
    rintro ⟨a,ha,hb⟩ hg
    exact hg.no_floor ha hb
  have he : J ≠ 0 ↔ Floor f := ⟨hi,fun hf he => hn hf (hz he)⟩
  exact ⟨J,hJ,he.trans i.floor_iff,he,hz,fun hw =>
    Classical.byContradiction fun hj => hn (hi hj) hw⟩

theorem Outcome.singular_iff (i : Outcome D f) (H : Journey M e D f) :
    ¬ Detection.Hyperbolic M D f ↔
      Tendsto (turn f) atTop (𝓝 0) ∧ SmallVisits f := by
  obtain ⟨J,hJ,hh,_,hw⟩ := i.alternatives H
  rw [←hh,not_not]
  exact ⟨fun he => ⟨he ▸ hJ,hw.mp he⟩,fun h => hw.mpr h.2⟩

end BoundedPair
end Tidal

end ThreeBody.Space
