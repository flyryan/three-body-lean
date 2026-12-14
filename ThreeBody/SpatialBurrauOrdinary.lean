module

public import ThreeBody.SpatialBurrauRectangles

/-! # Direct comparison with any solution of the ordinary equations -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

/-- A statement requiring only derivatives of the physical position.
There is no assumption about energy, regularization or future existence. -/
def Solves (D : Set ℝ) (F : ℝ → Triple3) :=
  F 0 = initial ∧ deriv F 0 = 0 ∧
  ∀ t ∈ D, HasDerivAt F (deriv F t) t ∧
    HasDerivAt (deriv F) (masses.accel (F t)) t

lemma smooth (H : MaximalFlight masses initial 0 univ f)
    (ha : ∀ t, Newton.Apart (f t) (1/2500)) : Solves univ f := by
  refine ⟨H.position,H.velocity.deriv,fun t _ => ?_⟩
  have h := (H.flight.laws t (mem_univ t)).regular ((ha t).ordinary (by norm_num))
  exact ⟨h.2.1.hasDerivAt,h.2.2⟩

theorem Solves.agree (h : Solves univ f) (ha : ∀ t, Newton.Apart (f t) (1/2500))
    (ho : IsOpen D) (hc : IsPreconnected D) (hz : 0 ∈ D) (hg : Solves D g) :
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
    (v := Release.field masses) (show (0:ℝ) ∈ Ioo a b from ⟨hlo.1,hhi.1⟩)
    (fun s _ => Release.field_regular masses ((ha s).ordinary (by norm_num)))
    (fun s _ => (h.2.2 s (mem_univ s)).1.prodMk (h.2.2 s (mem_univ s)).2)
    (fun s hs => (hg.2.2 s (hd hs)).1.prodMk (hg.2.2 s (hd hs)).2)
    (by rw [h.1,h.2.1,hg.1,hg.2.1])
  exact (congrArg Prod.fst (H (show t ∈ Ioo a b from ⟨hlo.2,hhi.2⟩))).symm

end Burrau

end ThreeBody.Space
