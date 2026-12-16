module

public import ThreeBody.SpatialSideTransport

/-! # Rational coordinates and the executable distance test -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

open scoped RealInnerProductSpace
open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
open Signal (Branched analytic_series translated)
variable {F : Set ℝ} {Q W : Triple3} {h : Triple3 → ℝ} {w : ℕ → Sphere}
variable {n : ℕ}

namespace Exact

abbrev Point := ThreeValues ℚ
abbrev List3 := ThreeValues Point

def vec (x : Point) : E := !₂[(x.1:ℝ),(x.2.1:ℝ),(x.2.2:ℝ)]
def lift (P : List3) : Triple3 := ThreeValues.map vec P

def valid (P : List3) := P.2.1 ≠ P.1 ∧ P.2.2 ≠ P.2.1 ∧ P.1 ≠ P.2.2
instance valid_dec (P : List3) : Decidable (valid P) := by
  unfold valid
  infer_instance

def dot (x y : Point) := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2

def products (P Q : List3) :=
  (dot (P.2.1-P.1) (Q.2.1-Q.1),dot (P.2.2-P.2.1) (Q.2.2-Q.2.1),dot (P.1-P.2.2) (Q.1-Q.2.2))

def terms (P V : List3) : Readout ℚ :=
  ⟨products P P, products P V, products V V,
    dot (P.2.1-P.1) (V.2.2-V.2.1) - dot (V.2.1-V.1) (P.2.2-P.2.1)⟩

def result (P V Q W : List3) := compareData (terms P V) (terms Q W)

lemma vec_injective : Function.Injective vec := by
  intro x y h
  have hh (i : Fin 3) := congrArg (fun v : E => v i) h
  have ha := hh 0
  have hb := hh 1
  have hc := hh 2
  simp [vec] at ha hb hc
  exact Prod.ext ha (Prod.ext hb hc)

theorem valid_iff (P : List3) : valid P ↔ Sundman.ordinary (lift P) := by
  simp only [ordinary_edges,sub_ne_zero,lift,ThreeValues.map,ne_eq,vec_injective.eq_iff,valid]

lemma dot_sub (x y z u : Point) :
    (dot (x-y) (z-u) : ℝ) = ⟪vec x-vec y,vec z-vec u⟫ := by
  simp [dot,dot3,vec]

theorem terms_cast (P V : List3) :
    Readout.map (fun x : ℚ => (x:ℝ)) (terms P V) = input (lift P) (lift V) := by
  simp only [Readout.map,terms,products,ThreeValues.map,Rat.cast_sub,
    dot_sub,input,skew,lift,a,b,c]

end Exact

end ThreeBody.Space.Sides
