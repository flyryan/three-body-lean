module

public import ThreeBody.SpaceArithHopf

/-! # Shared one-edge and opposite-edge terms in the regularized equations -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

/-- The quantities which each edge contributes to both other equations. -/
structure Edge (α : Type) where
  radius : α
  covector : Tri α
  diagonal : α

structure Change (α : Type) where
  velocity : Quad α
  force : Quad α
  flux : Tri α

variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}

structure RelEdge (Rel : α → ℝ → Prop) (q : Edge α) (r : ℝ) (b : E) (d : ℝ) : Prop where
  radius : Rel q.radius r
  covector : Rel3 Rel q.covector b
  diagonal : Rel q.diagonal d

structure RelChange (Rel : α → ℝ → Prop) (q : Change α) (x y : U) (z : E) : Prop where
  velocity : Rel4 Rel q.velocity x
  force : Rel4 Rel q.force y
  flux : Rel3 Rel q.flux z

def Ops.edge (A : Ops α) (i j c h : α) (u w : Quad α) : Edge α :=
  let diagonal := A.mul (A.mul (A.add i j) (A.dot4 w w)) (A.literal (1/8))
  ⟨A.dot4 u u,A.halfMap u w,A.sub diagonal (A.mul (A.mul h h) c)⟩

/-- The mass inverses are supplied in cyclic order, beginning at the
first vertex of the current edge. The remaining two edges are p and q. -/
def Ops.change (A : Ops α) (i j k e : α) (p q : Edge α) (u w : Quad α) : Change α :=
  let h := A.mul (A.mul (A.add i j) p.radius) q.radius
  let d := A.plus3 (A.scale3 (A.mul (A.neg j) q.radius) p.covector)
    (A.scale3 (A.mul (A.neg i) p.radius) q.covector)
  let a := A.sub (A.sub (A.add (A.mul q.radius p.diagonal) (A.mul p.radius q.diagonal))
    (A.mul k (A.dot3 p.covector q.covector))) (A.mul (A.mul e p.radius) q.radius)
  let x := zip4 A.add (A.scale4 (A.mul h (A.literal (1/4))) w)
    (A.scale4 (A.literal (1/2)) (A.transpose u d))
  let y := zip4 A.sub (A.scale4 (A.mul (A.literal (-2)) a) u)
    (A.scale4 (A.literal (1/2)) (A.transpose w d))
  ⟨x,y,A.flux u w x y⟩

variable {i j k c h g : α} {ia ja ka ca ha : ℝ} {u w : Quad α} {u' w' : U}

lemma Models.edge (H : Models A Rel) (hi : Rel i ia) (hj : Rel j ja)
    (hc : Rel c ca) (hh : Rel h ha) (hu : Rel4 Rel u u') (hw : Rel4 Rel w w') :
    RelEdge Rel (A.edge i j c h u w) (‖u'‖^2) (B u' w')
      ((ia+ja)*‖w'‖^2/8-ha^2*ca) :=
  ⟨H.norm4 hu,H.halfMap hu hw,
    H.sub (H.eighth (H.mul (H.add hi hj) (H.norm4 hw))) (H.mul (H.square hh) hc)⟩

lemma Models.change (H : Models A Rel) {p q : Edge α} {r s f l : ℝ} {b d : E}
    (hi : Rel i ia) (hj : Rel j ja) (hk : Rel k ka) (he : Rel g e)
    (hp : RelEdge Rel p r b f) (hq : RelEdge Rel q s d l)
    (hu : Rel4 Rel u u') (hw : Rel4 Rel w w') :
    let D := (-ja * s) • b + (-ia * r) • d
    let x := X ((ia+ja)*r*s) D u' w'
    let y := Y (s*f + r*l - ka*⟪b,d⟫ - e*r*s) D u' w'
    RelChange Rel (A.change i j k g p q u w) x y (db u' w' x y) := by
  have h₀ := H.mul (H.mul (H.add hi hj) hp.radius) hq.radius
  have hd := H.plus3 (H.scale3 (H.mul (H.neg hj) hq.radius) hp.covector)
    (H.scale3 (H.mul (H.neg hi) hp.radius) hq.covector)
  have ha := H.sub (H.sub (H.add (H.mul hq.radius hp.diagonal) (H.mul hp.radius hq.diagonal))
    (H.mul hk (H.dot3 hp.covector hq.covector))) (H.mul (H.mul he hp.radius) hq.radius)
  have hx := H.add4 (H.scale4 (H.quarter h₀) hw) (H.scale4 H.half (H.transpose hu hd))
  have hy := H.sub4 (H.scale4 (H.mul H.neg_two ha) hu) (H.scale4 H.half (H.transpose hw hd))
  exact ⟨hx,hy,H.flux hu hw hx hy⟩

end Arithmetic

end ThreeBody.Space
