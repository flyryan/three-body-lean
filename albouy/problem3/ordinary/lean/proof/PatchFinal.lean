import PatchRank

/-! The two recorded matrix boxes suffice for a density test on an arbitrary physical level. -/
namespace Three.Patch
noncomputable section
open MvPolynomial RealPhase RealPhase.Data Filter Topology
variable {n : ℕ} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

def recorded (X : OffsetRank.RealTable) : Prop :=
  OffsetRank.boxes OffsetRank.aL OffsetRank.aH X ∨
  OffsetRank.boxes OffsetRank.bL OffsetRank.bH X

theorem criterion {a : U} {g : U → W} {L : U →L[ℝ] W}
    (d : HasStrictFDerivAt g L a)
    (p : ∀ᶠ w in 𝓝 a, g w ∈ cartVars '' S)
    (T : W →ₗ[ℝ] (Fin 12 → ℝ))
    (e : recorded (fun i => OffsetRank.project (T (L (Pi.single i 1))))) : family S := by
  refine ⟨g,L,a,d,injective T ?_,p⟩
  rcases e with r|r
  · exact OffsetRank.tilted.2.2 _ r
  · exact OffsetRank.scalene.2.2 _ r

theorem all (s : S ⊆ m.shell h ℓ) (r : family S) :
    cartEquations S=cartEquations (m.shell h ℓ) ∧
    equationsOf S=equationsOf (m.shell h ℓ) := by
  obtain ⟨_,w⟩ := independent r
  exact dense s w

theorem propagate (s : S ⊆ m.shell h ℓ) (r : family S) {f : Phase}
    (a : ∀ z∈S, observe (relative z) f=0) :
    ∀ z∈m.shell h ℓ, observe (relative z) f=0 := by
  have k : f ∈ equationsOf S := by
    rintro _ ⟨z,u,rfl⟩
    exact a _ u
  rw [(all s r).2] at k
  exact fun z u => k _ (Set.mem_image_of_mem _ u)

end
end Three.Patch
