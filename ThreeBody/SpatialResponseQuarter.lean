module

public import ThreeBody.SpatialResponseVariation
public import ThreeBody.SpatialNominalAgreement

/-! # Allowing a change in the prediction variable itself -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

open Seven

variable {σ : Fin 7 → ℝ}

/-- The table uses x = l/2 where l multiplies every starting velocity. -/
def Quarter (l : ℝ) (F : ℝ → Triple3) (σ : Fin 7 → ℝ) :=
  ∀ i, |σ i-(data i).time.center (l/2)| < (data i).time.width/4 ∧
    |Nominal.readings F σ i-(data i).distance.center (l/2)| < (data i).distance.width/4

theorem within_quarter {l : ℝ} (ha : Nominal.Agreement F σ) (h : |l-1| ≤ 1/2^84) :
    Quarter l F σ := by
  have hx : |l/2-1/2| ≤ 1/2^85 := by
    rw [abs_le] at h ⊢
    constructor <;> linarith only [h.1,h.2]
  intro i
  exact ⟨center_quarter (table_slopes i).1 hx (ha.estimates i).1,
    center_quarter (table_slopes i).2 hx (ha.estimates i).2⟩

lemma quarter_enclosed {o : Output} {x y : ℝ}
    (h : |y-o.center x| < o.width/4) : o.encloses x y := by
  unfold Output.encloses
  linarith only [abs_nonneg (y-o.center x),h]

theorem Quarter.within {l : ℝ} (h : Quarter l F σ) :
    Seven.Within (l/2) σ (Nominal.readings F σ) :=
  fun i => ⟨quarter_enclosed (h i).1,quarter_enclosed (h i).2⟩

theorem predictions {l : ℝ} (he : Enumeration F 0 12 Nominal.list σ)
    (h : |l-1| ≤ 1/2^84) :
    Nominal.Agreement F σ ∧ Quarter l F σ ∧ Seven.Within (l/2) σ (Nominal.readings F σ) := by
  have ha := Nominal.matching he
  have hq := within_quarter ha h
  exact ⟨ha,hq,hq.within⟩

end Newton.Family

end ThreeBody.Space
