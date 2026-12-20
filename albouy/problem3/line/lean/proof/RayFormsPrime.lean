import RayFormsPieces

/-! Every nonempty prime collinear family on a zero-angular-momentum shell has one of these forms. -/
namespace Three.RayForms
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineOrbit ApsisEnergy RayClosed
variable {m : Data} {h t : ℝ} {b r : Snapshot} {S T : Set Snapshot}
  {σ : Edge → ℝ} {n : ℕ} {f : Fin n → Restriction.R}


theorem prime (s : S ⊆ m.shell h 0) (i : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : Straight S) (p : m.Persists S) :
    allowed m h S := by
  rcases LinePhysical.classify s i c p u with ⟨⟨t,k,q⟩,_⟩|⟨_,_,_,σ,j,n,f,v⟩
  · have y : S ⊆ ApsisEnergy.locus m t h 0 := fun _ w => ⟨s w,q _ w⟩
    obtain ⟨n,f,r⟩ := ApsisRay.finite y i p c
    exact ⟨n,f,Or.inl ⟨t,k,r⟩⟩
  refine ⟨n,f,Or.inr ⟨σ,j,?_⟩⟩
  ext r
  exact ⟨fun a => ⟨s a,(v r).mp a⟩,fun a => (v r).mpr a.2⟩

theorem pieces (s : S ⊆ m.shell h 0) (c : m.algebraicOnEnergy h S)
    (u : Straight S) (p : m.Persists S)
    {Q} (i : Q∈(cartEquations S).minimalPrimes) :
    allowed m h (cartPiece S Q) := by
  have y := cartPiece_equations s i
  have j : (cartEquations (cartPiece S Q)).IsPrime := by rw [y];exact i.1.1
  exact prime (cartPiece_sub s Q) j (piece_closed s c i)
    (fun r k => u r k.1) ((persists_pieces s c).mp p Q i)

end
end Three.RayForms
