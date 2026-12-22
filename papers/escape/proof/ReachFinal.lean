import ReachConverse

/-! Every prime preserved algebraic family with free velocities at zero angular momentum is recovered by finitely many derivatives of position equations with lengths. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {u : Triple} {e : V ℝ} {σ : Edge → ℝ} {J : V ℝ → Prop}


theorem classify (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (n : Reach.free ℓ S) :
    (m.algebraicOnEnergy h S ∧ m.Persists S) ↔
      ∃ (d : ℕ) (f : Fin d → domain) (N : ℕ), Ideal.span (Set.range f)=lifted S ∧
        stop m f N ∧ S=cut m h ℓ f N := by
  refine ⟨fun i => Reach.finite s p i.1 i.2 n,?_⟩
  rintro ⟨d,f,N,_,b,rfl⟩
  exact ⟨cut_closed m f N h ℓ,cut_persistent b h ℓ⟩

theorem zero (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (n : ¬algebraicRates S) :
    (m.algebraicOnEnergy h S ∧ m.Persists S) ↔
      ∃ (d : ℕ) (f : Fin d → domain) (N : ℕ), Ideal.span (Set.range f)=lifted S ∧
        stop m f N ∧ S=cut m h 0 f N :=
  classify s p (Or.inr ⟨rfl,n⟩)

theorem rigidity (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : Reach.free ℓ S)
    (v : C ⊆ m.shell h ℓ) (j : (cartEquations C).IsPrime)
    (e : m.algebraicOnEnergy h C) (l : m.Persists C) (a : Reach.free ℓ C) :
    S=C ↔ lifted S=lifted C := by
  refine ⟨fun i => congrArg lifted i,fun i => ?_⟩
  exact Set.Subset.antisymm ((comparison_of_flow v j e l a s u).mpr i.ge)
    ((comparison_of_flow s p c u n v l).mpr i.le)

theorem ordinary {I : Set ℝ} {q v : ℝ → Triple} {t : ℝ}
    (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : Reach.free ℓ S)
    (a : m.CartesianMotion I q v) (i : t∈I) (l : (q t,v t)∈m.shell h ℓ) :
    (q t,v t)∈S ↔ ∀ y∈I, q y∈Place.positions S := by
  have b : Trace.arc I q v ⊆ m.shell h ℓ := by
    rintro _ ⟨y,j,rfl⟩
    exact (m.shell_real h ℓ).2.1 a i j l
  rw [←Reach.on_arc s p c u n a b]
  exact ⟨fun g y j => u a i j g,fun g => g t i⟩

end
end Three.Reach
