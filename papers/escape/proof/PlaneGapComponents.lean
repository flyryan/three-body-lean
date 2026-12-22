import PlaneGapSeven

/-! All components of a proper, preserved algebraic family have height at least eight. -/
namespace Three.PlaneGap
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {P : Ideal CartesianRing}


lemma low (d : (cartEquations S).height < 8) :
    ∃ P ∈ (cartEquations S).minimalPrimes, P.height < 8 := by
  by_contra! u
  apply d.not_ge
  rw [Ideal.height_eq_inf_minimalPrimes]
  exact le_iInf₂ u

lemma equal_piece (s : S ⊆ planar m h ℓ) (l : ℓ ≠ 0) (u : m.Persists S)
    (c : m.algebraicOnEnergy h S) (j : P ∈ (cartEquations S).minimalPrimes)
    (b : P.height < 8) : cartPiece S P = planar m h ℓ := by
  have a := level s
  have e := cartPiece_equations a j
  have p : (cartEquations (cartPiece S P)).IsPrime := by rw [e];exact j.1.1
  exact whole (fun _ k => s k.1) l p ((persists_pieces a c).mp u _ j)
    (piece_closed a c j) (by rw [e];exact b)

theorem gap (s : S ⊆ planar m h ℓ) (l : ℓ ≠ 0) (u : m.Persists S)
    (c : m.algebraicOnEnergy h S) :
    S = planar m h ℓ ∨ 8 ≤ (cartEquations S).height := by
  by_cases d : 8 ≤ (cartEquations S).height
  · exact .inr d
  obtain ⟨P,j,b⟩ := low (lt_of_not_ge d)
  have w := equal_piece s l u c j b
  refine .inl (Set.Subset.antisymm s ?_)
  rw [←w]
  exact fun _ k => k.1

theorem prime (m : Data) (h : ℝ) (l : ℓ ≠ 0) :
    (cartEquations (planar m h ℓ)).IsPrime := by
  obtain ⟨s,_,u,c,k⟩ := planar_real m h l
  obtain ⟨P,j,b⟩ := low (S:=planar m h ℓ) (by rw [k]; norm_num)
  have t := cartPiece_equations s.1 j
  rw [equal_piece (Set.Subset.refl _) l u c j b] at t
  rw [t]
  exact j.1.1

end
end Three.PlaneGap
