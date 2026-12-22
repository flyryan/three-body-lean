import ForceSplitFinal

/-! A distance relation detects the symmetry whenever velocity freedom remains. -/
namespace Three.VelocityGap
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}


variable (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0)
include s p u n

theorem free_iff (v : ¬algebraicRates S) :
    (cartEquations S).height=(positionEquations S).height+5 ↔ Shape.lengths S := by
  refine ⟨fun k => (ForceSplit.symmetry s p u n k).lengths,?_⟩
  intro d
  have y := Dilation.change_forbidden (Dilation.distort n d)
  rcases rate_trichotomy s p u n with ⟨i,z⟩|⟨i,_⟩|⟨_,k,_⟩
  · have := Tilt.pos_prime s p
    rcases z with ⟨j,_⟩|⟨j,_,a⟩|⟨j,_⟩
    · exact (Shape.independent (Ideal.height_eq_zero_iff_eq_bot.mp j) d).elim
    · exact (y (Tilt.all_plane s p (by rw [i,j];norm_num) u a)).elim
    exact (y (Tilt.all_two s p (by rw [i,j];norm_num) u j.ge)).elim
  · exact i
  exact (v k).elim

theorem lengths (v : ¬algebraicRates S) :
    Shape.lengths S ↔ m.isosceles S :=
  ⟨fun l => ForceSplit.symmetry s p u n ((free_iff s p u n v).mpr l),fun a => a.lengths⟩

theorem detect :
    (cartEquations S).height=(positionEquations S).height+5 ↔
      m.isosceles S ∧ ¬algebraicRates S := by
  refine ⟨fun k => ⟨ForceSplit.symmetry s p u n k,?_⟩,
    fun ⟨j,v⟩ => (free_iff s p u n v).mpr j.lengths⟩
  obtain ⟨i,t⟩ := (middle_case s p k).1
  exact fun a => t (a i)

end
end Three.VelocityGap
