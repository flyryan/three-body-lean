import ShearProjection

/-! Finite tests using only ordinary Cartesian position polynomials as the initial constraints. -/
namespace Three.Shear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SquareClasses
variable {E : Type} [Field E] {D F : E → E} {x y : V E} {d : Law D}
  {B : Subring E} {i j k : E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot} {φ : Phase →+* E}
  {N n : ℕ} {f : Fin n → R}


lemma tests (s : C ⊆ m.shell h ℓ) (j : m.Invariant (equationsOf C)) :
    C⊆Reach.cut m h ℓ (RealPhase.pos ∘ f) N ↔
      Ideal.span (Set.range f) ≤ positionEquations C := by
  rw [Reach.cut_largest s j,Ideal.span_le,Set.range_subset_iff]
  have read (r : Snapshot) (i : r∈C) (t : Fin n) :
      pick r.1.pair ((RealPhase.pos ∘ f) t) = MvPolynomial.eval r.1.pair (f t) := by
    rw [←Reach.forget r]
    exact applyQ (s i).1 (f t)
  exact ⟨fun q t r i => (read r i t).symm.trans (q r i t),
    fun q r i t => (read r i t).trans (q t r i)⟩

theorem finite_test (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (a : Ideal.span (Set.range f)=positionEquations S)
    (b : Reach.stop m (RealPhase.pos ∘ f) N) :
    S=Reach.cut m h ℓ (RealPhase.pos ∘ f) N := by
  have v : Reach.cut m h ℓ (RealPhase.pos ∘ f) N ⊆ m.shell h ℓ := fun _ i => i.1
  have l := Reach.cut_persistent b h ℓ
  have j := invariant_set (fun _ i => (v i).1) l
  refine Set.Subset.antisymm ((tests s (invariant_set (fun _ i => (s i).1) u)).mpr a.le)
    ((stable s p c u k v j).mpr ?_)
  rw [←a]
  exact (tests v j).mp (Set.Subset.refl _)

end
end Three.Shear
