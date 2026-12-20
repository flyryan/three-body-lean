import ApsisFamilyImages

/-! At nonzero spin the varying eccentricity vector specializes to that of every compatible Euler state. -/
namespace Three.ApsisFamily
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineKepler ApsisEnergy
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h t k : ℝ} {ℓ : V ℝ}
  {r b : Snapshot} {S : Set Snapshot} {P : Ultrafilter State}


lemma normal (w : Ruler.At m h ℓ S φ) (a : S ⊆ ApsisEnergy.locus m t h ℓ) :
    (scalar φ ∘ Ruler.spin m t ℓ) ⋆₃ (φ ∘ A (μ m t))=0 := by
  rw [←H_at w a,←map_dot,w.vanishes]
  rintro _ ⟨z,i,rfl⟩
  rw [map_dot,read_H (w.valid z i),read_A (w.valid z i)]
  exact ApsisEnergy.normal z _

lemma size (w : Ruler.At m h ℓ S φ) (a : S ⊆ ApsisEnergy.locus m t h ℓ)
    (j : b∈ApsisEnergy.locus m t h ℓ) :
    (φ ∘ A (μ m t)) ⋆₃ (φ ∘ A (μ m t))=scalar φ (apsis m t b ⋆₃ apsis m t b) := by
  rw [←map_dot]
  apply scalar_at w
  intro z i
  rw [map_dot,read_A (w.valid z i)]
  exact (ApsisEnergy.circle (a i)).trans (ApsisEnergy.circle j).symm

theorem orientation (w : Ruler.At m h ℓ S (germAt P)) (n : ¬fixed m t S)
    (a : S ⊆ ApsisEnergy.locus m t h ℓ) (g : ℓ≠0) (j : b∈ApsisEnergy.locus m t h ℓ) :
    ∃ l : Place.Link (ApsisCircle.embed P) (ApsisCircle.embed P),
      l.vec (germAt P ∘ A (μ m t)) (ApsisCircle.embed P ∘ apsis m t b) :=
  ApsisCircle.circle (Ruler.spin_ne m t g) (varies w n) (normal w a) (ApsisEnergy.plane j)
    (size w a j)

end
end Three.ApsisFamily
