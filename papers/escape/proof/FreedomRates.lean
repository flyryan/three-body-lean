import FreedomCount

/-! Algebraic velocity coordinates over positions, with no distance
variables and no field extensions in the statement. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction MvPolynomial
variable {S : Set Snapshot}

def rateEquation (S : Set Snapshot) (i : Idx) : Prop :=
  ∃ f : Polynomial R, (∃ j, f.coeff j∉positionEquations S) ∧
    ∀ r∈S, Polynomial.eval₂ (eval r.1.pair) (r.2.pair i) f=0

def algebraicRates (S : Set Snapshot) := ∀ i, rateEquation S i

namespace Freedom

lemma at_snapshot (f : Polynomial R) (i : Idx) (r : Snapshot) :
    eval₂Hom (eval r.1.pair) r.2.pair (Polynomial.eval₂ C (X i) f)=
      Polynomial.eval₂ (eval r.1.pair) (r.2.pair i) f := by
  rw [Polynomial.hom_eval₂,eval₂Hom_X',
    show (eval₂Hom (eval r.1.pair) r.2.pair).comp C=eval r.1.pair from
      RingHom.ext fun _ => eval₂Hom_C _ _ _]

lemma nonzero (S : Set Snapshot) (f : Polynomial R) :
    f.map (Ideal.Quotient.mk (base (equations S)))≠0 ↔
      ∃ j, f.coeff j∉positionEquations S := by
  rw [positions]
  constructor
  · intro k
    by_contra! b
    apply k
    ext j
    rw [Polynomial.coeff_map,Polynomial.coeff_zero,Ideal.Quotient.eq_zero_iff_mem]
    exact b j
  rintro ⟨j,k⟩ y
  have a := congrArg (fun t : Polynomial (R ⧸ positionEquations S) => t.coeff j) y
  rw [Polynomial.coeff_map,Polynomial.coeff_zero,Ideal.Quotient.eq_zero_iff_mem] at a
  exact k a

lemma physical (i) : constrains (equations S) i ↔ rateEquation S i := by
  simp only [constrains,rateEquation,nonzero,mem,at_snapshot]

end Freedom

theorem rate_count (p : (cartEquations S).IsPrime) (U : Finset Idx)
    (g : ∀ i∈U, rateEquation S i) :
    (positionEquations S).height+U.card≤(cartEquations S).height := by
  rw [←Freedom.counted,←Freedom.positions]
  exact Freedom.count (Freedom.valid p) U (fun i w => (Freedom.physical i).mpr (g i w))

theorem rates_iff (p : (cartEquations S).IsPrime) :
    (cartEquations S).height=(positionEquations S).height+6 ↔ algebraicRates S := by
  rw [←Freedom.counted,←Freedom.positions,Freedom.iff_constraints (Freedom.valid p)]
  exact forall_congr' fun _ => Freedom.physical _

end
end Three.RealPhase.Data
