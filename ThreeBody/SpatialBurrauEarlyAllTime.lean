module

public import ThreeBody.SpatialBurrauEarlyMargins

/-! # Sharper clearance and escape bounds in both time directions -/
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

namespace Early

def After (P : Triple3) (s : ℝ) : Prop :=
  Newton.Apart P (1/2485) ∧ (303/5 ≤ s →
    Newton.Apart P (1/288) ∧ ‖pair P‖ < 9/8 ∧
    47/10+21/10*(s-303/5) < ‖away P‖)

lemma Enclosure.forward (h : Enclosure r plain) (hp : Nearby r Q V)
    (H : MaximalFlight masses Q V D f) (ht : 0 ≤ t) : t ∈ D ∧ After (f t) t := by
  obtain ⟨T,hT,hc,hq,hv⟩ := h hp H
  have hw := plain_time hT
  obtain ⟨hm,hd⟩ := hc T (right_mem_Icc.mpr hw.1)
  have hl : Launch f D T :=
    ⟨⟨_,near_energy hp,H.flight⟩,hm,
      hd.ordinary (lt_of_lt_of_le (by norm_num) gap_floor),(locate hq hv).leaving⟩
  have he := hl.escape H
  by_cases hy : T ≤ t
  · refine ⟨he.domain hy,(he.separation t hy).weaken (by norm_num),fun _ =>
      ⟨he.separation t hy,he.binary t hy,?_⟩⟩
    linarith only [he.distance t hy,hw.2]
  obtain ⟨hi,ha⟩ := hc t ⟨ht,le_of_not_ge hy⟩
  exact ⟨hi,ha.weaken gap_floor,fun hs => (hy (hw.2.trans hs)).elim⟩

theorem Enclosure.both (h : Enclosure r plain) (hp : Nearby r Q V)
    (H : MaximalFlight masses Q V D f) (t : ℝ) : After (f t) |t| := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact (h.forward hp H ht).2
  obtain ⟨D',g,G⟩ := spatial masses Q (-V) hp.ordinary
  obtain ⟨hs,hg⟩ := h.forward hp.neg G (neg_nonneg.mpr ht)
  have hh := flip_future hp.ordinary H G hs
  rw [neg_neg] at hh
  rw [abs_of_nonpos ht,hh.2]
  exact hg

structure FamilyOrbit (Q V : Triple3) (f : ℝ → Triple3) : Prop where
  path : Permanent Q V f
  bounds : ∀ t, After (f t) |t|
  ellipse : ∃ A B, Follows f 72 A B

theorem Enclosure.all_time (h : Enclosure r plain) (hp : Nearby r Q V) :
    ∃! f, FamilyOrbit Q V f := by
  have hh : Encloses r := Enclosure.sufficient h
  obtain ⟨f,hf,hu⟩ := Encloses.permanent hh hp
  obtain ⟨H,H'⟩ := Reaches.launched (Encloses.reaches hh hp) (Encloses.reaches hh hp.neg)
    hp.ordinary hp.energy hf
  exact ⟨f,⟨hf,Enclosure.both h hp H,H'.follows H⟩,fun g hg => hu g hg.path⟩

end Early

end Burrau

end ThreeBody.Space
