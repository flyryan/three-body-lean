import LineShapeConverse

/-! Euler shapes or all collinear states on the permitted directed lines -/
namespace Three.LineShape
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic Ruler Axial
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E} {σ : Edge → ℝ} {F Z : E → E} {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {ℓ : V ℝ}


def Euler (m : Data) (S : Set Snapshot) :=
  ∃ t, central m t ∧ ∀ r∈S, Alike m r t

lemma Euler.single (e : Euler m S) : SingleShape S := by
  obtain ⟨t,_,b⟩ := e
  exact ⟨t,fun r h => (b r h).pos⟩

theorem Euler.reflected (s : S ⊆ m.shell h ℓ) (e : Euler m S) :
    ∀ q v w : Triple, (q,v)∈S → (q,w)∈S → w=v ∨ w=reflection m q v := by
  obtain ⟨t,_,b⟩ := e
  exact fun _ _ _ i j => recognize (s i) (s j) (b _ i) (b _ j)

theorem euler_iff (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : Straight S) (l : ℓ ≠ 0 ∨ h = 0) :
    Euler m S ↔ algebraicRates S := by
  refine ⟨fun e => algebraic s p u e.single,fun b => ?_⟩
  by_cases j : ℓ = 0
  · obtain rfl := l.resolve_left (not_not.mpr j)
    subst ℓ
    exact common s p u a b
  exact Ruler.same s p u j a

theorem shape_iff (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : Straight S) (l : ℓ ≠ 0 ∨ h = 0) :
    SingleShape S ↔ algebraicRates S :=
  ⟨algebraic s p u,fun b => ((euler_iff s p u a l).mpr b).single⟩

theorem classify (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (a : Straight S)
    (l : ℓ ≠ 0 ∨ h = 0) :
    (Euler m S ∧ (cartEquations S).height = (positionEquations S).height+6 ∧
      ∀ q v w : Triple, (q,v)∈S → (q,w)∈S → w=v ∨ w=reflection m q v) ∨
    (ℓ=0 ∧ h=0 ∧ ¬SingleShape S ∧
      (cartEquations S).height = (positionEquations S).height+5 ∧ Collinear.Description m h S) := by
  by_cases b : algebraicRates S
  · have e := (euler_iff s p u a l).mpr b
    exact Or.inl ⟨e,(rates_iff p).mpr b,e.reflected s⟩
  obtain rfl := straight_zero s p u a b
  have z := (Collinear.free_iff s p (a.fixed s (first_order (fun _ i => (s i).1) u))).mpr b
  exact Or.inr ⟨rfl,l.resolve_left (not_not.mpr rfl),fun v => b (algebraic s p u v),
    z,((Collinear.classify s p c).mp ⟨u,a,z⟩).2⟩

end
end Three.LineShape
