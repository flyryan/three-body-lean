module

public import ThreeBody.SpaceArithEdge
public import ThreeBody.SpaceArithBlock

/-! # Collect the three edge equations before the common gauge correction -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}

structure Stencil (α : Type) where
  first : Change α
  second : Change α
  third : Change α
  r : α
  l : α

structure RelStencil (Rel : α → ℝ → Prop) (a : Stencil α) (M : Masses) (e : ℝ)
    (x : Sphere) : Prop where
  first : RelChange Rel a.first (X₁ M x.1) (hY₁ M e x.2.2 x.1)
    (db x.1.1.1 x.1.2.1 (X₁ M x.1) (hY₁ M e x.2.2 x.1))
  second : RelChange Rel a.second (X₂ M x.1) (hY₂ M e x.2.2 x.1)
    (db x.1.1.2.1 x.1.2.2.1 (X₂ M x.1) (hY₂ M e x.2.2 x.1))
  third : RelChange Rel a.third (X₃ M x.1) (hY₃ M e x.2.2 x.1)
    (db x.1.1.2.2 x.1.2.2.2 (X₃ M x.1) (hY₃ M e x.2.2 x.1))
  r : Rel a.r (R x.1)
  l : Rel a.l (ell x)

def stencil (A : Ops α) (P : Params α) (v : Row α) : Stencil α :=
  let u := v.1.1
  let w := v.1.2
  let h := v.2.2
  let a := A.edge P.inv₁ P.inv₂ P.c₁ h u.1 w.1
  let b := A.edge P.inv₂ P.inv₃ P.c₂ h u.2.1 w.2.1
  let c := A.edge P.inv₃ P.inv₁ P.c₃ h u.2.2 w.2.2
  let d := A.change P.inv₁ P.inv₂ P.inv₃ P.energy b c u.1 w.1
  let f := A.change P.inv₂ P.inv₃ P.inv₁ P.energy c a u.2.1 w.2.1
  let g := A.change P.inv₃ P.inv₁ P.inv₂ P.energy a b u.2.2 w.2.2
  let r := A.add (A.add a.radius b.radius) c.radius
  ⟨d,f,g,r,A.mul r (A.mul (A.mul a.radius b.radius) c.radius)⟩

lemma stencil_spec (H : Models A Rel) (hp : Represents Rel P M e δ)
    {a : Row α} (h : RelRow Rel a x) :
    RelStencil Rel (stencil A P a) M e x := by
  have i := H.edge hp.inv₁ hp.inv₂ hp.c₁ h.height h.p.u.one h.p.w.one
  have j := H.edge hp.inv₂ hp.inv₃ hp.c₂ h.height h.p.u.two h.p.w.two
  have k := H.edge hp.inv₃ hp.inv₁ hp.c₃ h.height h.p.u.three h.p.w.three
  have d := H.change hp.inv₁ hp.inv₂ hp.inv₃ hp.energy j k h.p.u.one h.p.w.one
  have f := H.change hp.inv₂ hp.inv₃ hp.inv₁ hp.energy k i h.p.u.two h.p.w.two
  have g := H.change hp.inv₃ hp.inv₁ hp.inv₂ hp.energy i j h.p.u.three h.p.w.three
  have r := H.add (H.add i.radius j.radius) k.radius
  exact ⟨d,f,g,r,H.mul r (H.mul (H.mul i.radius j.radius) k.radius)⟩

end Arithmetic

end ThreeBody.Space
