module

public import ThreeBody.SpaceFlyoutCriterion

/-! # Direct escape criterion and uniqueness against any classical motion -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open Burrau
namespace Flyout

variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k L j : ℝ}

variable {g : ℝ → Triple3}

theorem Criterion.escape (h : Criterion M Q V) (H : MaximalFlight M Q V D f) :
    ∃ L, Escape M L (pace M Q V) (saved M Q V) f D 0 := by
  obtain ⟨L,hL⟩ := h.choose
  exact ⟨L,hL.escape le_rfl H⟩

theorem Criterion.exists (h : Criterion M Q V) :
    ∃ D f L, MaximalFlight M Q V D f ∧
      Escape M L (pace M Q V) (saved M Q V) f D 0 := by
  obtain ⟨L,hL⟩ := h.choose
  obtain ⟨D,f,H,u⟩ := hL.exists le_rfl
  exact ⟨D,f,L,H,u⟩

/-- Ordinary twice differentiable Newtonian motion on the indicated time interval. -/
def Classical (M : Masses) (Q V : Triple3) (D : Set ℝ) (F : ℝ → Triple3) :=
  F 0 = Q ∧ deriv F 0 = V ∧
  ∀ t ∈ D, HasDerivAt F (deriv F t) t ∧
    HasDerivAt (deriv F) (M.accel (F t)) t

lemma classical (H : MaximalFlight M Q V univ f)
    (hd₀ : 0 < d) (ha : ∀ t, Newton.Apart (f t) d) : Classical M Q V univ f := by
  refine ⟨H.position,H.velocity.deriv,fun t _ => ?_⟩
  have h := (H.flight.laws t (mem_univ t)).regular ((ha t).ordinary hd₀)
  exact ⟨h.2.1.hasDerivAt,h.2.2⟩

theorem Classical.agree (h : Classical M Q V univ f) (hd₀ : 0 < d) (ha : ∀ t, Newton.Apart (f t) d)
    (ho : IsOpen D) (hc : IsPreconnected D) (hz : 0 ∈ D) (hg : Classical M Q V D g) :
    EqOn g f D := by
  intro t ht
  have hl : min 0 t ∈ D := by rcases min_choice (0:ℝ) t with h|h <;> simp [h,hz,ht]
  have hr : max 0 t ∈ D := by rcases max_choice (0:ℝ) t with h|h <;> simp [h,hz,ht]
  obtain ⟨a,_,ha',ha''⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hl)
  obtain ⟨_,b,hb',hb''⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hr)
  have hd : Ioo a b ⊆ D := by
    intro u hu
    rcases le_total u (min 0 t) with hs|hs
    · exact ha'' ⟨hu.1,hs.trans_lt ha'.2⟩
    rcases le_total (max 0 t) u with hs'|hs'
    · exact hb'' ⟨hb'.1.trans_le hs',hu.2⟩
    exact hc.Icc_subset hl hr ⟨hs,hs'⟩
  have hlo : a < 0 ∧ a < t := lt_min_iff.mp ha'.1
  have hhi : 0 < b ∧ t < b := max_lt_iff.mp hb'.2
  have H := unique_phase (f := fun s => (f s,deriv f s)) (g := fun s => (g s,deriv g s))
    (v := Release.field M) (show (0:ℝ) ∈ Ioo a b from ⟨hlo.1,hhi.1⟩)
    (fun s _ => Release.field_regular M ((ha s).ordinary hd₀))
    (fun s _ => (h.2.2 s (mem_univ s)).1.prodMk (h.2.2 s (mem_univ s)).2)
    (fun s hs => (hg.2.2 s (hd hs)).1.prodMk (hg.2.2 s (hd hs)).2)
    (by rw [h.1,h.2.1,hg.1,hg.2.1])
  exact (congrArg Prod.fst (H (show t ∈ Ioo a b from ⟨hlo.2,hhi.2⟩))).symm


end Flyout

end ThreeBody.Space
