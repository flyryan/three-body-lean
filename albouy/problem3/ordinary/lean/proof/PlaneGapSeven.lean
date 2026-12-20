import PlaneGapSix

/-! There is no seventh independent equation, even for a permanently collinear component. -/
namespace Three.PlaneGap
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {P : Ideal CartesianRing}


theorem no_seven (s : S ⊆ planar m h ℓ) (l : ℓ ≠ 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (c : m.algebraicOnEnergy h S) : (cartEquations S).height ≠ 7 := by
  intro j
  have a := level s
  have z := fixed s l
  have d := Tilt.rank a p z
  by_cases f : Ruler.Straight S
  · rcases Collinear.dichotomy a p u f with ⟨v,_⟩|⟨v,_⟩
    · exact l v
    have q := add_le_add_left d (6:ℕ∞)
    rw [←v,j] at q
    norm_num at q
  have b : ∃ r ∈ S, area r ≠ 0 := by
    by_contra! k
    exact f k
  by_cases t : (positionEquations S).height ≤ 2
  · apply PlaneRank.exclude a p u b t z
    rw [j,le_antisymm t d];norm_num
  have e : 3 ≤ (positionEquations S).height :=
    (ENat.add_one_le_iff (show (2:ℕ∞) ≠ ⊤ by simp)).mpr (lt_of_not_ge t)
  have r : (cartEquations S).height ≤ (positionEquations S).height + 4 := by
    rw [j,show (7:ℕ∞) = 3+4 by norm_num]
    exact add_le_add_left e _
  have w := saturated s l p u c (le_antisymm r (Freedom.lower a p b))
  rw [w,(planar_real m h l).2.2.2.2] at j
  norm_num at j

lemma whole (s : S ⊆ planar m h ℓ) (l : ℓ ≠ 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (c : m.algebraicOnEnergy h S) (k : (cartEquations S).height < 8) :
    S = planar m h ℓ := by
  have a : (cartEquations S).height ≤ 7 :=
    (ENat.lt_add_one_iff (by simp)).mp (by norm_num;exact k)
  have d := lt_of_le_of_ne a (no_seven s l p u c)
  exact six s l p u c ((ENat.lt_add_one_iff (by simp)).mp (by norm_num;exact d))

end
end Three.PlaneGap
