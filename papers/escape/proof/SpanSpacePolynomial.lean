import SpanSpaceBasis

/-! Polynomial tests on arbitrary mixtures of an edge and any one of the four columns. -/
namespace Three.SpanSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}


open MvPolynomial

def blend {K : Type} [CommRing K] (b : Fin 4 → V K) (i : Fin 4) (a c : K) :=
  a • b 0+c • b i

def blendPair (b : Fin 4 → V ℝ) (i : Fin 4) (a c d f : ℝ) :=
  pack (blend b i a c) (blend b i d f)

def test (i : Fin 4) (a c d f : ℝ) (p : R) :=
  eval₂ sc (pack (blend Shape.list i (sc a) (sc c)) (blend Shape.list i (sc d) (sc f))) p

lemma readBlend (v : m.Valid r) (i : Fin 4) (a c : ℝ) :
    observe (relative r) ∘ blend Shape.list i (sc a) (sc c)=
      blend (Shape.vectors r) i a c := by
  have z (j) : observe (relative r) ∘ Shape.list j=Shape.vectors r j :=
    congrFun (Shape.read v) j
  rw [blend,map_addv,smap,smap,read_scalar v,read_scalar v,z,z,blend]

lemma readTest (v : m.Valid r) (i : Fin 4) (a c d f : ℝ) (p : R) :
    observe (relative r) (test i a c d f p)=eval (blendPair (Shape.vectors r) i a c d f) p := by
  rw [test,Place.mapped,show (observe (relative r)).comp sc=RingHom.id ℝ from
    RingHom.ext (read_scalar v)]
  have w : observe (relative r) ∘
      pack (blend Shape.list i (sc a) (sc c)) (blend Shape.list i (sc d) (sc f)) =
      blendPair (Shape.vectors r) i a c d f := by
    funext j
    rcases j with j|j
    · exact congrFun (readBlend v i a c) j
    exact congrFun (readBlend v i d f) j
  rw [w]
  rfl

end
end Three.SpanSpace
