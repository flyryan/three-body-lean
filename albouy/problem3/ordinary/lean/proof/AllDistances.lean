import ShapeOpen

/-! Distance relations cost at least six constraints even when
the prescribed angular momentum vector vanishes. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {S : Set Snapshot}

theorem component_distances (a : S ⊆ m.shell h ℓ) (p : P∈(equationsOf S).minimalPrimes)
    (s : m.Persists S) (k : P.height≤5) (f : SidePoly) (v : sideMap f∈P) : f=0 := by
  by_contra bad
  obtain ⟨g,e,d⟩ := compress (I:=P.comap sideMap) v bad
  change sideMap (doubled g)∈P at e
  rw [←squared_eq] at e
  obtain ⟨r,y,z⟩ := noncollinear a p s k
  apply d
  apply MvPolynomial.funext_set (fun _ => Set.Ioo (1:ℝ) 2) (fun _ =>
    Set.Ioo_infinite (by norm_num))
  intro v hv
  obtain ⟨i,j,b,c,t⟩ := Restriction.lengths (x:=r.1.b-r.1.a) (y:=r.1.c-r.1.b) z
    (s:=v) (fun l => hv l (Set.mem_univ _))
  rw [map_zero,←t,←eval_squares]
  exact within a p s k y i j b c _ e

theorem all_distances (a : S ⊆ m.shell h ℓ) (s : m.Persists S)
    (k : (cartEquations S).height≤5)
    (f : SidePoly) (v : ∀ r∈S, eval (dist r.1.pair) f=0) : f=0 := by
  have b : ∀ r∈S, m.Valid r := fun _ g => (a g).1
  rw [cartesian_count b] at k
  have c : ∃ P∈(equationsOf S).minimalPrimes, P.height≤5 := by
    by_contra! bad
    have w : 6≤(equationsOf S).height := by
      rw [Ideal.height_eq_inf_minimalPrimes,show (6:ℕ∞)=5+1 by norm_num]
      exact le_iInf₂ fun Q q => (ENat.add_one_le_iff (by simp)).mpr (bad Q q)
    exact (by norm_num : ¬(6:ℕ∞)≤5) (w.trans k)
  obtain ⟨P,p,t⟩ := c
  apply component_distances a p s t
  apply p.1.2
  rintro _ ⟨r,w,rfl⟩
  rw [read_sides (b _ w),v _ w]

theorem distance_cost (a : S ⊆ m.shell h ℓ) (s : m.Persists S)
    (f : SidePoly) (n : f≠0) (v : ∀ r∈S, eval (dist r.1.pair) f=0) :
    6≤(cartEquations S).height := by
  rw [show (6:ℕ∞)=5+1 by norm_num]
  apply (ENat.add_one_le_iff (by simp)).mpr
  exact lt_of_not_ge fun t => n (all_distances a s t f v)

#print axioms component_distances
#print axioms all_distances
#print axioms distance_cost
end
end Three.RealPhase.Data
