import LinePhysicalTests

/-! Collinear prime Cartesian families at all energies and all angular momenta. -/
namespace Three.LinePhysical
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic LineOrder LineAxis Jacobi Ruler Axial LineShape
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E}
  {σ : Edge → ℝ} {F : E → E} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}
  {i j k : I}


theorem euler_iff (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : Straight S) :
    Euler m S ↔ algebraicRates S := by
  refine ⟨fun e => algebraic s p u e.single,fun b => ?_⟩
  by_cases j : ℓ = 0
  · subst ℓ
    exact zero s p u a b
  exact Ruler.same s p u j a

theorem shape_iff (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : Straight S) :
    SingleShape S ↔ algebraicRates S :=
  ⟨algebraic s p u,fun b => ((euler_iff s p u a).mpr b).single⟩

theorem classify (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (a : Straight S) :
    (Euler m S ∧ (cartEquations S).height = (positionEquations S).height+6 ∧
      ∀ q v w : Triple, (q,v)∈S → (q,w)∈S → w=v ∨ w=reflection m q v) ∨
    (ℓ=0 ∧ ¬SingleShape S ∧
      (cartEquations S).height = (positionEquations S).height+5 ∧ Collinear.Description m h S) := by
  by_cases b : algebraicRates S
  · have e := (euler_iff s p u a).mpr b
    exact Or.inl ⟨e,(rates_iff p).mpr b,e.reflected s⟩
  obtain rfl := straight_zero s p u a b
  have z := (Collinear.free_iff s p (a.fixed s (first_order (fun _ i => (s i).1) u))).mpr b
  exact Or.inr ⟨rfl,fun v => b (algebraic s p u v),
    z,((Collinear.classify s p c).mp ⟨u,a,z⟩).2⟩

end
end Three.LinePhysical
