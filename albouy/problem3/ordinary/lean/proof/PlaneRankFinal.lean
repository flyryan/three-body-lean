import PlaneRankReal

/-! Height seven forces algebraic velocities outside equal-partner symmetry. -/
namespace Three.PlaneRank
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Frame RealPhase.Fibre SpinRead MvPolynomial
variable {E : Type} [Field E] [CharZero E] {m : Data} {h : ℝ} {ℓ : V ℝ}
  {φ : Phase →+* E} {S : Set Snapshot} {A : Fibre.Axes E}


theorem planar_cases (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : ∃ r∈S, area r≠0)
    (k : (positionEquations S).height≤2) (f : onePlane S) :
    (positionEquations S).height=2 ∧ ((cartEquations S).height=6 ∨
      ((cartEquations S).height=8 ∧ algebraicRates S ∧ finiteRates S)) := by
  have d := le_antisymm k (Tilt.rank s p f)
  refine ⟨d,?_⟩
  rcases rate_trichotomy s p u a with ⟨j,_⟩|⟨j,_⟩|⟨j,b,c⟩
  · left;rw [j,d];norm_num
  · exact (exclude s p u a k f j).elim
  right
  exact ⟨by rw [j,d];norm_num,b,c⟩

theorem classify (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0) (b : ¬m.isosceles S)
    (t : (cartEquations S).height=(positionEquations S).height+5) :
    ℓ≠0 ∧ ¬Shape.lengths S ∧ oneFreeRate S ∧ ¬planeRelation S ∧ Projective.cone S=⊥ ∧
      (positionEquations S).height=1 ∧ (cartEquations S).height=6 := by
  obtain ⟨l,h,a,j|⟨e,_,k,_⟩⟩ := Aspect.classify s p u n b t
  · exact ⟨l,h,a,j⟩
  exact (exclude s p u n k.le ⟨ℓ,l,e⟩ t).elim

theorem small (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0) (b : ¬m.isosceles S)
    (a : ¬algebraicRates S) :
    (positionEquations S).height≤2 ∧ (cartEquations S).height≤6 := by
  rcases rate_trichotomy s p u n with ⟨i,y⟩|⟨i,_,_⟩|⟨_,h,_⟩
  · rw [i]
    rcases y with ⟨k,_⟩|⟨k,_⟩|⟨k,_⟩ <;> rw [k] <;> norm_num
  · obtain ⟨_,_,_,_,_,j,k⟩ := classify s p u n b i
    rw [j,k];norm_num
  exact (a h).elim

theorem finite (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0) (b : ¬m.isosceles S)
    (e : 3≤(positionEquations S).height ∨ 7≤(cartEquations S).height) :
    (cartEquations S).height=(positionEquations S).height+6 ∧
      algebraicRates S ∧ finiteRates S := by
  have t : algebraicRates S := by
    by_contra y
    obtain ⟨j,k⟩ := small s p u n b y
    rcases e with z|z
    · exact (by norm_num : ¬(3:ℕ∞)≤2) (z.trans j)
    exact (by norm_num : ¬(7:ℕ∞)≤6) (z.trans k)
  exact ⟨(rates_iff p).mpr t,t,rates_finite s p t⟩

end
end Three.PlaneRank
