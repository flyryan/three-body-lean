import ApsisBlocksForms

/-! Finite unions of entire Euler shapes and single fixed eccentricities are exactly all the preserved algebraic collinear sets at nonzero spin. -/
namespace Three.ApsisBlocks
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial ApsisEnergy
variable {m : Data} {h t : ℝ} {ℓ B : V ℝ} {b r : Snapshot} {S T : Set Snapshot}
  {G : Set (Set Snapshot)}


theorem pieces (s : S ⊆ m.shell h ℓ) (c : m.algebraicOnEnergy h S)
    (u : Straight S) (p : m.Persists S) (g : ℓ≠0)
    {Q} (i : Q∈(cartEquations S).minimalPrimes) :
    allowed m h ℓ (cartPiece S Q) := by
  have y := cartPiece_equations s i
  have j : (cartEquations (cartPiece S Q)).IsPrime := by rw [y];exact i.1.1
  obtain ⟨t,w,a,l⟩ := ApsisFamily.prime (cartPiece_sub s Q) g j
    ((persists_pieces s c).mp p Q i) (piece_closed s c i) (fun r k => u r k.1)
  refine ⟨t,w,?_⟩
  rcases l with v|⟨r,k,d⟩
  · exact Or.inl v
  right
  refine ⟨apsis m t r,?_⟩
  ext b
  rw [d]
  exact ApsisEnergy.same (a k)

theorem classify (g : ℓ≠0) :
    (S ⊆ m.shell h ℓ ∧ m.algebraicOnEnergy h S ∧ Straight S ∧ m.Persists S) ↔
    built m h ℓ S := by
  refine ⟨?_,assemble⟩
  rintro ⟨s,c,u,p⟩
  let W := (cartEquations S).minimalPrimes
  have f : W.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  refine ⟨cartPiece S '' W,f.image _,?_,?_⟩
  · rintro _ ⟨Q,i,rfl⟩
    exact pieces s c u p g i
  ext r
  constructor
  · intro v
    obtain ⟨Q,i,j⟩ := cartPiece_cover v
    exact ⟨_,Set.mem_image_of_mem _ i,j⟩
  rintro ⟨_,⟨Q,_,rfl⟩,j⟩
  exact j.1

end
end Three.ApsisBlocks
