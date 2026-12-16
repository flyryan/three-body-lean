module

public import ThreeBody.SpatialCongruenceOrbit

/-! # Exactly which rotation remains ambiguous -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}


/-- Reflect the relative velocities about the common radial expansion.
The factor may have either sign. -/
def flipped (P V : Triple3) :=
  (2 * ⟪a P,a V⟫ / ⟪a P,a P⟫) • P - V

lemma edge_a (t : ℝ) : a (t • P - V) = t • a P - a V := by
  change t • P.2.1 - V.2.1 - (t • P.1 - V.1) = t • (P.2.1-P.1) - (V.2.1-V.1)
  rw [smul_sub]
  abel

lemma edge_b (t : ℝ) : b (t • P - V) = t • b P - b V := by
  change t • P.2.2 - V.2.2 - (t • P.2.1 - V.2.1) = t • (P.2.2-P.2.1) - (V.2.2-V.2.1)
  rw [smul_sub]
  abel

lemma edge_c (t : ℝ) : c (t • P - V) = t • c P - c V := by
  change t • P.1 - V.1 - (t • P.2.2 - V.2.2) = t • (P.1-P.2.2) - (V.1-V.2.2)
  rw [smul_sub]
  abel

theorem skew_flipped (P V : Triple3) : skew P (flipped P V) = -skew P V := by
  rw [skew,skew,flipped,edge_a,edge_b,inner_sub_right,inner_sub_left,
    real_inner_smul_left,real_inner_smul_right]
  ring

lemma same_data (h : t * ⟪x,x⟫ = 2 * ⟪x,v⟫) :
    data x (t • x - v) = data x v := by
  have hm : ⟪x,t • x - v⟫ = ⟪x,v⟫ := by
    rw [inner_sub_right,real_inner_smul_right,h]
    ring
  refine Prod.ext rfl (Prod.ext hm ?_)
  change ⟪t • x - v,t • x - v⟫ = ⟪v,v⟫
  rw [inner_sub_left,real_inner_smul_left,hm,inner_sub_right,
    real_inner_smul_right,real_inner_comm x v]
  ring

theorem rows_flipped (ho : Sundman.ordinary P) (hu : Uniform P V) :
    rows P (flipped P V) = rows P V := by
  have ha : a P ≠ 0 := ((ordinary_edges P).mp ho).1
  have hn : ⟪a P,a P⟫ ≠ 0 := by rw [real_inner_self_eq_norm_sq];positivity
  have hh := div_mul_cancel₀ (2*⟪a P,a V⟫) hn
  simp only [Uniform,rows,data,Prod.mk.injEq] at hu
  rw [rows,flipped,edge_a,edge_b,edge_c]
  refine Prod.ext (same_data hh) (Prod.ext (same_data ?_) (same_data ?_))
  · rw [←hu.1.1,←hu.1.2.1]
    exact hh
  rw [←hu.2.1,←hu.2.2.1,←hu.1.1,←hu.1.2.1]
  exact hh

/-- On a permanently equilateral record the only possible ambiguity in
initial data is this explicit sign change. -/
theorem alternatives (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q)
    (hu : Uniform P V) (hr : rows P V = rows Q W) :
    Equivalent P V Q W ∨ Equivalent P (flipped P V) Q W := by
  by_cases he : skew P V = skew Q W
  · exact Or.inl (criterion.mpr ⟨hr,he⟩)
  have hf := rows_flipped ho hu
  refine Or.inr (criterion.mpr ⟨hf.trans hr,?_⟩)
  have hv : Uniform Q W := by unfold Uniform at *;rwa [←hr]
  have hg := rows_flipped hp hv
  have hz : skew P V ≠ 0 := by
    intro hn
    have hq : skew Q W ≠ 0 := fun e => he (hn.trans e.symm)
    have hj := two hr hg.symm
    rw [skew_flipped,hn] at hj
    rcases hj with h|h|h <;> exact hq (by linarith)
  have hj := two hf hr
  rw [skew_flipped] at hj ⊢
  exact (hj.resolve_left (fun h => hz (by linarith))).resolve_left he

end ThreeBody.Space.Congruence
