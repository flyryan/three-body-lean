module

public import ThreeBody.SpatialMassProbeRational

/-! # From a certificate to an exact comparison for the physical share -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassProbe
open Rarity.Arc Rarity.Opt Rarity.MassBand
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}

variable {Q Z T W L : ℚ}

/-- A rational sample point strictly inside or strictly outside the interval. -/
def Inside (q z : ℝ) := 0<z ∧ z<1/2 ∧ Transfer.edge z<q
def Outside (q z : ℝ) := 0<z ∧ z<1/2 ∧ q<Transfer.edge z

lemma Input.curve (h : Input q z t w) : 1<parameter z (1-z) :=
  unequal h.share.1 (by linarith only [h.share.2])
    (by linarith only [h.share.2])

lemma yes.interior (h : yes Q Z T W) : Inside Q Z := by
  have hp := box.input h.1
  have hc := cast_allow h.2
  rw [curve_cast,Rat.cast_div,Rat.cast_ofNat] at hc
  exact ⟨hp.share.1,hp.share.2,(MassBand.strict hp.curve hp.ratio).mpr
    (allow_real hp.offset hp.normal hp.site hc)⟩

lemma no.exterior (h : no Q Z T W L) : Outside Q Z := by
  have hp := box.input h.1
  have hc := cast_reject h.2.2
  rw [curve_cast,Rat.cast_div,Rat.cast_ofNat] at hc
  have hz := reject_real hp.offset hp.normal hp.site (by exact_mod_cast h.2.1 : (0:ℝ)<L) hc
  refine ⟨hp.share.1,hp.share.2,?_⟩
  exact lt_of_not_ge (fun he => hz.not_ge ((MassBand.first hp.curve hp.ratio).mp he))

lemma bracket (g : Window q s t) (hp : 0<z) (hu : z<1/2) :
    (Transfer.edge z≤q ↔ s≤z ∧ z≤t) ∧ (Transfer.edge z<q ↔ s<z ∧ z<t) := by
  have hb : 0<1-z := by linarith only [hu]
  have hn : z<1-z := by linarith only [hu]
  have h := g.bracket hp hb hn.ne
  rwa [lighter,min_eq_left hn.le,add_sub_cancel,div_one] at h

lemma Inside.locate (h : Inside q z) (g : Window q s t) : s<z ∧ z<t :=
  (bracket g h.1 h.2.1).2.mp h.2.2

lemma Outside.locate (h : Outside q z) (g : Window q s t) : z<s ∨ t<z := by
  have hn := mt (bracket g h.1 h.2.1).1.mpr h.2.2.not_ge
  exact (not_and_or.mp hn).imp lt_of_not_ge lt_of_not_ge

end MassProbe
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
