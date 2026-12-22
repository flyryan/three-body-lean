import BoundaryQuotientFinal

/-! Removing a proper position equation and then returning to the entire family. -/
namespace Three.RateFinite
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology BoundaryFocus RateModel
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


def part (S : Set Snapshot) (f : R) := {r∈S | eval r.1.pair f≠0}

lemma proper {f : R} (n : f∉positionEquations S) : positionEquations (part S f)≠⊤ := by
  intro e
  apply n
  intro r w
  by_contra v
  have g : (1:R)∈positionEquations (part S f) := by rw [e];trivial
  exact one_ne_zero ((map_one _).symm.trans (g r ⟨w,v⟩))

lemma below {T : Set Snapshot} {r : Snapshot} (h : r∈T) :
    positionEquations T ≤ RingHom.ker (eval r.1.pair) :=
  fun _ e=>e _ h

lemma restore {f : R} {i : Idx} {p : Polynomial R}
    (n : ∃ j,p.coeff j∉positionEquations (part S f))
    (a : ∀ r∈part S f,Polynomial.eval₂ (eval r.1.pair) (r.2.pair i) p=0) :
    rateEquation S i := by
  obtain ⟨j,g⟩:=n
  refine ⟨Polynomial.C f*p,⟨j,?_⟩,?_⟩
  · rw [Polynomial.coeff_C_mul]
    intro b
    apply g
    intro r k
    have z:=b r k.1
    rw [map_mul] at z
    exact (mul_eq_zero.mp z).resolve_left k.2
  intro r k
  rw [Polynomial.eval₂_mul,Polynomial.eval₂_C]
  by_cases e : eval r.1.pair f=0
  · rw [e,zero_mul]
  rw [a r ⟨k,e⟩,mul_zero]

end
end Three.RateFinite
