import Invariants
/-! Conservation and leading velocity terms of H and L. -/
namespace Three
noncomputable section
open MvPolynomial
variable {R K : Type*} [Field R] [Field K]

def WeightV (n : ℕ) (x : V (Poly K)) := ∀ i, Hom n (x i)
namespace WeightV
variable {n m : ℕ} {x y : V (Poly K)}
lemma add (u : WeightV n x) (v : WeightV n y) : WeightV n (x+y) :=
  fun i => (u i).add (v i)
lemma scale (u : WeightV n x) (r : K) : WeightV n ((C r:Poly K) • x) :=
  fun i => (u i).C_mul r
lemma dot (u : WeightV n x) (v : WeightV m y) : Hom (n+m) (x ⋆₃ y) :=
  (((u 0).mul (v 0)).add ((u 1).mul (v 1))).add ((u 2).mul (v 2))
lemma wedge (u : WeightV n x) (v : WeightV m y) : WeightV (n+m) (x ×₃ y) := by
  have g (i j) : Hom (n+m) (x i*y j-x j*y i) := ((u i).mul (v j)).sub ((u j).mul (v i))
  intro i
  fin_cases i
  · exact g 1 2
  · exact g 2 0
  · exact g 0 1
end WeightV

namespace System
variable (M : System R K)
def pot (e : Edge) := M.κ e / M.rho e
def potential := M.pot .x+M.pot .y+M.pot .z
def energy := M.kin-C M.potential

lemma weight_v (e) : WeightV 1 (M.vel e) := by
  have a : WeightV 1 (M.vel .x) := fun _ => isHomogeneous_X _ _
  have b : WeightV 1 (M.vel .y) := fun _ => isHomogeneous_X _ _
  cases e
  · exact a
  · exact b
  · exact a.add b
lemma weight_q (e) : WeightV 0 (M.q e) :=
  fun _ => isHomogeneous_C _ _
lemma weight_first : WeightV 1 (M.first (M.vel .x) (M.vel .y)) :=
  ((((M.weight_v .x).scale _).add ((M.weight_v .y).scale _)).scale _)
lemma weight_second : WeightV 1 (M.second (M.vel .x) (M.vel .y)) :=
  ((((M.weight_v .x).scale _).add ((M.weight_v .y).scale _)).scale _)
lemma weight_kin : Hom 2 M.kin :=
  (((M.weight_v .x).dot M.weight_first).add ((M.weight_v .y).dot M.weight_second)).C_mul _
lemma weight_ang : WeightV 1 M.ang :=
  ((M.weight_q .x).wedge M.weight_first).add ((M.weight_q .y).wedge M.weight_second)

lemma energy_degree : M.energy.totalDegree≤2 :=
  (totalDegree_sub _ _).trans (max_le M.weight_kin.totalDegree_le (by simp))
lemma energy_top : HC 2 M.energy=M.kin := by
  rw [energy,HC,map_sub]
  have h := hc_hom M.weight_kin 2
  have j := HC_C_succ M.potential 1
  rw [ite_eq_left rfl] at h
  exact (congrArg₂ (·-·) h j).trans (sub_zero _)

variable [CharZero K]
lemma pot_rate (e) : M.D (C (M.pot e))= -M.F e M.kin := by
  have nz := M.rho_nz e
  have k : C (M.rho e)*C (M.pot e)= (C (M.κ e):Poly K) := by
    rw [←map_mul,pot,mul_div_cancel₀ _ nz]
  have u := congrArg M.D k
  rw [prodD M.law,M.dc _ (M.coupling e)] at u
  have l : (C (M.pot e):Poly K)=C (M.strength e)*C (M.rho e)*C (M.rho e) := by
    rw [←map_mul,←map_mul,pot,strength]
    congr 1
    field_simp
  apply mul_left_cancel₀ (C_ne_zero.mpr nz : (C (M.rho e):Poly K)≠0)
  rw [F,W,M.Vkin,←M.rho_rate]
  rw [l] at u ⊢
  linear_combination u

lemma conserve : M.flow M.energy=0 := by
  rw [energy,M.flow_law.sub,M.flow_C,M.force_weighted,M.stream_kin,
    potential,map_add,map_add,M.law.add,M.law.add,M.pot_rate,M.pot_rate,M.pot_rate]
  ring

#print axioms conserve
#print axioms energy_top
end System
end
end Three
