import ApsisEnergyReadings

/-! On the same signed Euler shape at fixed energy and spin the remaining Kepler reading is a point on one circle. -/
namespace Three.ApsisEnergy
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Ruler Axial LineShape
variable {m : Data} {h t k : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}


def apsis (m : Data) (t : ℝ) (r : Snapshot) := LineKepler.eccentric (μ m t) r
def locus (m : Data) (t h : ℝ) (ℓ : V ℝ) :=
  {b | b∈m.shell h ℓ ∧ Alike m b t}

lemma plane (a : r∈locus m t h ℓ) : Ruler.spin m t ℓ ⋆₃ apsis m t r=0 := by
  rw [←a.2.spin a.1]
  exact normal r _

theorem circle (a : r∈locus m t h ℓ) :
    apsis m t r ⋆₃ apsis m t r = (μ m t)^2+specific m t h*
      (Ruler.spin m t ℓ ⋆₃ Ruler.spin m t ℓ) := by
  rw [apsis,norm a.1.1,reading a.1 a.2]
  have d : LineKepler.moment r=Ruler.spin m t ℓ := a.2.spin a.1
  rw [d]

theorem same (u : r∈locus m t h ℓ) :
    b∈Trace.hull m r ↔ b∈locus m t h ℓ ∧ apsis m t b=apsis m t r := by
  have j := LineFiber.full (b:=b) u.1.1 u.2
  constructor
  · intro i
    exact ⟨⟨Trace.level u.1 i,(j.mp i).shape⟩,(j.mp i).lenz⟩
  rintro ⟨y,t⟩
  exact j.mpr ⟨y.1.1,y.2,(y.2.spin y.1).trans (u.2.spin u.1).symm,t,
    (reading y.1 y.2).trans (reading u.1 u.2).symm⟩

end
end Three.ApsisEnergy
