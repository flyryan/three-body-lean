module

public import ThreeBody.SpatialBurrauForce

/-! # Derivatives of the escape observables -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

lemma pair_deriv (h : HasDerivAt f Z t) :
    HasDerivAt (fun s => pair (f s)) (pair Z) t := by
  have hb : HasDerivAt (fun s => (f s).2.1) Z.2.1 t := h.snd.fst
  have hc : HasDerivAt (fun s => (f s).2.2) Z.2.2 t := h.snd.snd
  exact hc.sub hb

lemma away_deriv (h : HasDerivAt f Z t) :
    HasDerivAt (fun s => away (f s)) (away Z) t := by
  have ha : HasDerivAt (fun s => (f s).1) Z.1 t := h.fst
  have hb : HasDerivAt (fun s => (f s).2.1) Z.2.1 t := h.snd.fst
  have hc : HasDerivAt (fun s => (f s).2.2) Z.2.2 t := h.snd.snd
  exact ha.sub (((hb.const_smul (4:ℝ)).add (hc.const_smul (5:ℝ))).const_smul (1/9:ℝ))

lemma coord_deriv {g : ℝ → E} (h : HasDerivAt g x t) (i : Fin 3) :
    HasDerivAt (fun s => g s i) (x i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h

lemma turn_deriv (h : HasDerivAt f (g t) t) (h' : HasDerivAt g Z t) :
    HasDerivAt (fun s => turn (f s) (g s)) (turn (f t) Z) t := by
  have hv := coord_deriv (pair_deriv h)
  have ha := coord_deriv (pair_deriv h')
  convert! ((hv 0).mul (ha 1)).sub ((hv 1).mul (ha 0)) using 1
  simp only [turn,det]
  ring

lemma scalar_deriv (U : E) (h : HasDerivAt f Z t) :
    HasDerivAt (fun s => ⟪U,away (f s)⟫) ⟪U,away Z⟫ t := by
  simpa only [inner_zero_left,add_zero] using
    (hasDerivAt_const t U).inner ℝ (away_deriv h)

lemma pair_cont : Continuous pair :=
  continuous_snd.snd.sub continuous_snd.fst

lemma away_cont : Continuous away :=
  continuous_fst.sub <| ((continuous_snd.fst.const_smul (4:ℝ)).add
    (continuous_snd.snd.const_smul (5:ℝ))).const_smul (1/9:ℝ)

end Burrau

end ThreeBody.Space
