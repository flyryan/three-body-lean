import VelocityGapLengths

/-! Classification of the nonsymmetric case and an ordinary finite-list conclusion. -/
namespace Three.VelocityGap
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}


def unequal (m : Data) := m.m₁≠m.m₂ ∧ m.m₂≠m.m₃ ∧ m.m₃≠m.m₁

lemma unequal.none (c : unequal m) (S : Set Snapshot) : ¬m.isosceles S := by
  rintro ⟨i,j,d,e,_⟩
  have a := c.1
  have b := c.2.1
  have u := c.2.2
  cases i <;> cases j <;> simp [Jacobi.opposite,a,b,u,Ne.symm a,Ne.symm b,Ne.symm u] at d e

variable (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0)
include s p u n

theorem finite (l : Shape.lengths S) (b : ¬m.isosceles S) :
    (cartEquations S).height=(positionEquations S).height+6 ∧ algebraicRates S ∧ finiteRates S := by
  have a : algebraicRates S := by
    by_contra t
    exact b ((lengths s p u n t).mp l)
  exact ⟨(rates_iff p).mpr a,a,rates_finite s p a⟩

theorem unequal_finite (c : unequal m) (l : Shape.lengths S) :
    (cartEquations S).height=(positionEquations S).height+6 ∧ algebraicRates S ∧ finiteRates S :=
  finite s p u n l (c.none S)

theorem gap (b : ¬m.isosceles S) :
    ((cartEquations S).height=(positionEquations S).height+4 ∧ ¬Shape.lengths S) ∨
    ((cartEquations S).height=(positionEquations S).height+6 ∧
      algebraicRates S ∧ finiteRates S) := by
  rcases rate_trichotomy s p u n with ⟨i,_⟩|⟨i,_⟩|t
  · refine .inl ⟨i,?_⟩
    intro l
    have k := (finite s p u n l b).1
    have a := (ENat.add_le_add_iff_left (Ideal.height_ne_top (Tilt.pos_prime s p).ne_top)).mp
      (k.ge.trans i.le)
    norm_num at a
  · exact (b (ForceSplit.symmetry s p u n i)).elim
  exact .inr t

theorem classified (c : m.algebraicOnEnergy h S) (b : ¬m.isosceles S) :
    ((cartEquations S).height=(positionEquations S).height+4 ∧ SpanSpace.saturated m h ℓ S ∧
      ¬Shape.lengths S ∧ (ℓ≠0 → S=m.shell h ℓ ∨ S=Frame.planar m h ℓ)) ∨
    ((cartEquations S).height=(positionEquations S).height+6 ∧
      algebraicRates S ∧ finiteRates S) := by
  rcases gap s p u n b with ⟨i,z⟩|t
  · exact .inl ⟨i,(SpanSpace.classify s p c).mp ⟨u,i⟩,z,
      fun e => (SpanSpace.nonzero_iff s p c e).mp ⟨u,i⟩⟩
  exact .inr t

end
end Three.VelocityGap
