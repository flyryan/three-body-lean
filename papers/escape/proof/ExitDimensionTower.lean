import ExitOrdinaryFinal

/-! The phase ring is algebraic over its twelve Cartesian generators. -/
namespace Three.ExitDimension
noncomputable section
open Filter Topology MvPolynomial RealPhase RealPhase.Data Cardinal Algebra
variable {ι : Type} {P : Ideal Phase} {a : ι → Phase}


local instance : Algebra CartesianRing Phase := cartIn.toAlgebra
local instance : Algebra ℝ Phase := sc.toAlgebra

lemma algebraic : Algebra.IsAlgebraic CartesianRing Phase := by
  refine ⟨fun x=>?_⟩
  obtain ⟨u,i,h,k⟩:=denom_cart x
  rw [mul_comm] at k
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero i.ne_zero)
    h.isAlgebraic k.isAlgebraic

lemma dimension : trdeg ℝ Phase = 12 := by
  let : FaithfulSMul CartesianRing Phase :=
    (faithfulSMul_iff_algebraMap_injective CartesianRing Phase).mpr cartIn_inj
  let : IsScalarTower ℝ CartesianRing Phase :=
    IsScalarTower.of_algebraMap_eq fun x=>(cart_c x).symm
  let := algebraic
  rw [← trdeg_add_eq ℝ CartesianRing, trdeg_eq_zero (R:=CartesianRing),add_zero,
    MvPolynomial.trdeg_of_isDomain,lift_id,mk_fintype]
  norm_num [Idx]

lemma bound [Fintype ι] (h : Three.Radial.Free sc P a) :
    Fintype.card ι ≤ 12 := by
  have k : AlgebraicIndependent ℝ a := by
    apply algebraicIndependent_iff.mpr
    intro p e
    rw [aeval_eq_eval₂Hom] at e
    exact h p (e.symm ▸ P.zero_mem)
  have j := k.cardinalMk_le_trdeg
  rw [dimension,mk_fintype] at j
  exact_mod_cast j

end
end Three.ExitDimension
