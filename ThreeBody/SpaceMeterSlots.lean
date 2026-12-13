module

public import ThreeBody.SpaceMeterPair

/-! # Project the two rates without expanding the gravitational coefficients -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Meter
variable {M : Masses} {e b s t x y a P L : ℝ} {z : ℝ → Phase} {p : Phase} {v w : Sphere}

def Xslot (i : Fin 3) (M : Masses) (v : Sphere) :=
  entry i (X₁ M v.1,X₂ M v.1,X₃ M v.1)

def Yslot (i : Fin 3) (M : Masses) (e : ℝ) (v : Sphere) :=
  entry i (hY₁ M e v.2.2 v.1,hY₂ M e v.2.2 v.1,hY₃ M e v.2.2 v.1)

lemma root_rate (i : Fin 3) (M : Masses) (e : ℝ) (v : Sphere) :
    root i (sphereField M e v) = v.2.2 • (R v.1 • Xslot i M v) -
      chi M e v • root i v := by
  simp only [root,sphere_roots]
  unfold Xslot entry
  split
  · simp only [Prod.fst_sub,Prod.smul_fst,field]
  split
  · simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,field]
  simp only [Prod.snd_sub,Prod.smul_snd,field]

lemma momentum_rate (i : Fin 3) (M : Masses) (e : ℝ) (v : Sphere) :
    momentum i (sphereField M e v) =
      v.2.2 • (R v.1 • Yslot i M e v -
        (2:ℝ) • Lt (root i v) (numerator M e v.2.2 v.1)) - chi M e v • momentum i v := by
  simp only [momentum,sphereField,n,poly,Prod.snd_sub,Prod.smul_snd]
  unfold Yslot root entry
  split
  · simp only [Prod.fst_sub,Prod.smul_fst]
  split
  · simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd]
  simp only [Prod.snd_sub,Prod.smul_snd]

lemma slot_pair (H : Valid M e p) (t : ℝ) (i : Fin 3) :
    let v := pack p t
    ⟪momentum i v,Xslot i M v⟫ - ⟪root i v,Yslot i M e v⟫ =
      2*v.2.2^2*coeff M i*edge (i+1) v*edge (i+2) v := by
  fin_cases i
  · exact paired₁ H (height p t)
  · exact paired₂ H (height p t)
  · exact paired₃ H (height p t)

end Meter

end ThreeBody.Space
