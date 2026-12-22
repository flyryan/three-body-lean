import RayFormsPrime

/-! Complete finite-union classification of collinear families at fixed energy and zero angular momentum. -/
namespace Three.RayForms
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineOrbit ApsisEnergy RayClosed
variable {m : Data} {h t : ℝ} {b r : Snapshot} {S T : Set Snapshot}
  {σ : Edge → ℝ} {n : ℕ} {f : Fin n → Restriction.R}


theorem assemble (d : built m h S) :
    S ⊆ m.shell h 0 ∧ m.algebraicOnEnergy h S ∧ Straight S ∧ m.Persists S := by
  obtain ⟨G,k,u,rfl⟩ := d
  have v : ⋃₀ G ⊆ m.shell h 0 := by
    rintro _ ⟨T,i,j⟩
    exact (properties (u T i)).1 j
  refine ⟨v,ApsisBlocks.algebraic v (ApsisBlocks.finite k fun T i =>
    (properties (u T i)).2.2.2),?_,?_⟩
  · rintro b ⟨T,i,j⟩
    exact (properties (u T i)).2.1 _ j
  rintro I p w c s b i j ⟨T,y,g⟩
  exact ⟨T,y,(properties (u T y)).2.2.1 c i j g⟩

theorem classify :
    (S ⊆ m.shell h 0 ∧ m.algebraicOnEnergy h S ∧ Straight S ∧ m.Persists S) ↔
    built m h S := by
  refine ⟨?_,assemble⟩
  rintro ⟨s,c,u,p⟩
  let W := (cartEquations S).minimalPrimes
  have f : W.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  refine ⟨cartPiece S '' W,f.image _,?_,?_⟩
  · rintro _ ⟨Q,i,rfl⟩
    exact pieces s c u p i
  ext r
  constructor
  · intro v
    obtain ⟨Q,i,j⟩ := cartPiece_cover v
    exact ⟨_,Set.mem_image_of_mem _ i,j⟩
  rintro ⟨_,⟨Q,_,rfl⟩,j⟩
  exact j.1

end
end Three.RayForms
