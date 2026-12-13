module

public import ThreeBody.SpaceArithPolynomial

/-! # The same scalar program evaluated over real polynomials -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

open Polynomial

/-- A semantic reference used only by the proof. -/
noncomputable def formalOps : Ops ℝ[X] :=
  ⟨fun q => C (q:ℝ),(· + ·),(· - ·),(· * ·)⟩

noncomputable def realParams (M : Masses) (e δ : ℝ) : Params ℝ :=
  ⟨M.m₁⁻¹,M.m₂⁻¹,M.m₃⁻¹,c₁ M,c₂ M,c₃ M,e,δ⟩

noncomputable def formalParams (M : Masses) (e δ : ℝ) : Params ℝ[X] :=
  mapParams C (realParams M e δ)

def Evaluates (s : ℝ) (p : ℝ[X]) (x : ℝ) : Prop := p.eval s = x

lemma formal_models (s : ℝ) : Models formalOps (Evaluates s) where
  literal _ := eval_C
  add := by
    intro p q x y hp hq
    exact (eval_add (p := p) (q := q)).trans (congrArg₂ (·+·) hp hq)
  sub := by
    intro p q x y hp hq
    exact (eval_sub p q s).trans (congrArg₂ (·-·) hp hq)
  mul := by
    intro p q x y hp hq
    exact (eval_mul (p := p) (q := q)).trans (congrArg₂ (·*·) hp hq)

lemma formal_represents (s : ℝ) (M : Masses) (e δ : ℝ) :
    Represents (Evaluates s) (formalParams M e δ) M e δ :=
  ⟨eval_C,eval_C,eval_C,eval_C,eval_C,eval_C,eval_C,eval_C⟩

theorem formal_coeff (M : Masses) (e δ : ℝ) (u : ℕ → Sphere) (n : ℕ) (i : Coord) :
    (field formalOps (formalParams M e δ) (realPrefix u n) i).coeff n =
      sample (sampleField M e u n) i := by
  apply coeff_from_values
  intro j
  have hx : Tracks (Evaluates (j:ℝ)) (realPrefix u n) (prefixValue u n j) :=
    realPrefix_eval u n j
  exact field_spec (formal_models _) (formal_represents _ M e δ) hx i

end Arithmetic

end ThreeBody.Space
