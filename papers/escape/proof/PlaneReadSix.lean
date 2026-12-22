import PlaneReadBound

/-! Projection of a proper equation into any six Cartesian polynomial readings. -/
namespace Three.PlaneRead
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction _root_.Three.RealPhase.Data.Radial PlaneGap Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {S T : Set Snapshot} {r : Snapshot} {ι : Type} {v : ι → Phase} {f : Phase}


lemma rank (s : S ⊆ slice m h ℓ n) (a : compatible n ℓ)
    (b : f ∈ equationsOf S) (d : f ∉ equationsOf (slice m h ℓ n)) :
    7 ≤ (cartEquations S).height := by
  obtain ⟨_,_,_,_,p,k⟩ := properties m h a
  have y : equationsOf (slice m h ℓ n) < equationsOf S :=
    lt_of_le_not_ge (Family.antitone s) (fun u => d (u b))
  rw [cartesian_count (m:=m) (S:=S) (fun _ j => (s j).1.1)]
  rw [Ideal.height_eq_inf_minimalPrimes]
  apply le_iInf₂
  intro P j
  have := j.1.1
  have r := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_lt_of_le y j.1.2)
  rw [k] at r
  exact r

theorem six (s : S ⊆ slice m h ℓ n) (a : compatible n ℓ)
    (b : f ∈ equationsOf S) (d : f ∉ equationsOf (slice m h ℓ n))
    {v : Fin 6 → Phase} (u : Ordinary v) : Relation (readings v) S := by
  apply too_many (m:=m) (h:=h) (ℓ:=ℓ) (fun _ k => (s k).1) u 6 (by simp)
  exact lt_of_lt_of_le (by norm_num) (rank s a b d)

theorem first (m : Data) : Ordinary m.P₁ := by
  intro i
  change sc m.det⁻¹ * (sc (m.m₂⁻¹ + m.m₃⁻¹) * edgeV .x i +
    sc m.m₂⁻¹ * edgeV .y i) ∈ cartIn.range
  exact cartIn.range.mul_mem (ordinary_real _) (cartIn.range.add_mem
    (cartIn.range.mul_mem (ordinary_real _) (ucol i))
    (cartIn.range.mul_mem (ordinary_real _) (wcol i)))

theorem ordinary (m : Data) (A : Axes n) : Ordinary (flat m A) := by
  intro i
  fin_cases i
  · exact xcol.read A.i
  · exact xcol.read A.j
  · exact ycol.read A.i
  · exact ycol.read A.j
  · exact xcol.dot (first m)
  exact ycol.dot (first m)

end
end Three.PlaneRead
