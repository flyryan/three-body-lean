module

public import ThreeBody.SpatialMassProbeTest

/-! # Moving each rational sign check into the real numbers -/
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

variable {K Y U V Z : ℚ}

def exclude (k r t w m : ℚ) : Prop :=
  reject k m (Opt.Jet.rational r w t (k*t) eqn) (Opt.Jet.rational r w t (k*t) env)
def includePoint (k r t w : ℚ) : Prop :=
  allow (Opt.Jet.rational r w t (k*t) eqn) (Opt.Jet.rational r w t (k*t) env)
    (Opt.Jet.rational r w t (k*t) Opt.change)

lemma cast_reject (he : exclude K Y U V Z) :
    reject (K:ℝ) Z (Opt.Jet.real Y V U ((K:ℝ)*U) eqn)
      (Opt.Jet.real Y V U ((K:ℝ)*U) env) := by
  rw [←Rat.cast_mul,←Opt.Jet.lift_real,←Opt.Jet.lift_real]
  simp only [reject,Opt.Jet.lift,exclude] at he ⊢
  simpa only [Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_add,
    Rat.cast_mul,Rat.cast_div,Rat.cast_pow] using (Rat.cast_lt (K:=ℝ)).mpr he

lemma cast_allow (he : includePoint K Y U V) :
    allow (Opt.Jet.real Y V U ((K:ℝ)*U) eqn) (Opt.Jet.real Y V U ((K:ℝ)*U) env)
      (Opt.Jet.real Y V U ((K:ℝ)*U) Opt.change) := by
  rw [←Rat.cast_mul,←Opt.Jet.lift_real,←Opt.Jet.lift_real,←Opt.Jet.lift_real]
  simp only [allow,Opt.Jet.lift,includePoint] at he ⊢
  obtain ⟨a,b,c⟩ := he
  exact ⟨by simpa only [Rat.cast_zero] using (Rat.cast_lt (K:=ℝ)).mpr a,
    by simpa only [Rat.cast_zero,Rat.cast_add] using (Rat.cast_lt (K:=ℝ)).mpr b,
    by simpa only [Rat.cast_zero,Rat.cast_sub] using (Rat.cast_lt (K:=ℝ)).mpr c⟩

end MassProbe
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
