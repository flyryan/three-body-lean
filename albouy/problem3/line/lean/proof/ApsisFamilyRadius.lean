import ApsisFamilyCircle

/-! The final radius uses equality of specific energies alone. -/
namespace Three.ApsisFamily
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineKepler ApsisEnergy
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h t k : ℝ} {ℓ : V ℝ}
  {r b : Snapshot} {S : Set Snapshot} {P : Ultrafilter State}


lemma radius_at [CharZero E] (a : m.Valid b) (u : k≠0)
    (i : φ (E₂ k)=scalar φ (LineKepler.energy k b)) (l : Place.Link (scalar φ) (scalar φ))
    (z : l.vec (φ ∘ LineKepler.U) (scalar φ ∘ x b.2.pair)) :
    l.rel (φ R) (scalar φ (radius b)) := by
  have e : l.rel (Hodograph.energy (scalar φ k) (φ R) (φ ∘ LineKepler.U))
      (scalar φ (LineKepler.energy k b)) := by
    change l.rel (Hodograph.energy (φ (sc k)) (φ R) (φ ∘ LineKepler.U))
      (scalar φ (LineKepler.energy k b))
    rw [←mass_eval,i]
    exact l.const _
  have f := l.sub (l.dot z z) e
  rw [←map_dot (scalar φ),←map_sub (scalar φ)] at f
  have n := (map_ne_zero (scalar φ)).mpr (Hodograph.recover_size u (radius_ne a) (x b.2.pair)).1
  have j := l.div (l.times l.two (l.const k)) f n
  have r := (Hodograph.recover_size ((map_ne_zero (scalar φ)).mpr u) (size_ne φ) (φ ∘ LineKepler.U)).2
  rw [r] at j
  have e₀ := (Hodograph.recover_size u (radius_ne a) (x b.2.pair)).2
  rw [←e₀,map_div₀,map_mul,map_ofNat]
  exact j

end
end Three.ApsisFamily
