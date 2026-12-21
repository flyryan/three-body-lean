module

public import LineRibbon.Terms
public import LineRibbon.Machine

@[expose] public section
namespace LineRibbon
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


/-- Two linear equations and one conic omitting the last square.
No pivot in the linear equations is assumed to be nonzero. -/
structure Sample (R : Type) where
  s : R
  b : R
  v : R
  f : R
  u : R
  c₀ : R
  c₁ : R
  c₂ : R
  c₃ : R
  c₄ : R
  c₅ : R

namespace Sample
variable {R : Type} [CommRing R] (c : Sample R)

def leading := c.c₀*c.b^2 - c.c₁*c.b*c.s + c.c₂*c.s^2
def slope := c.c₄*c.s - c.c₃*c.b
def delta := c.b*c.v - c.f*c.s
def short := c.u*c.leading+c.slope*c.delta
def long := c.u*c.short + c.c₅*c.delta^2
def equation (a r w : R) := conic c.c₀ c.c₁ c.c₂ c.c₃ c.c₄ a r w

variable {a r w : R}

lemma cross (l : linear c.s c.b a r=0) (h : plane c.v c.f c.u a r w=0) :
    c.delta*r=c.u*c.s*w := by
  unfold delta
  unfold linear at l
  unfold plane at h
  linear_combination c.v*l-c.s*h

lemma rescale (l : linear c.s c.b a r=0) :
    c.leading*r^2+c.slope*r*c.s*w=c.s^2*c.equation a r w := by
  unfold leading slope equation conic
  unfold linear at l
  linear_combination (c.c₀*(c.b*r-c.s*a)-c.c₁*c.s*r-c.c₃*c.s*w)*l

lemma scaled (l : linear c.s c.b a r=0) (h : plane c.v c.f c.u a r w=0) :
    c.short*r^2=c.u*c.s^2*c.equation a r w := by
  unfold short
  linear_combination c.u*c.rescale l+c.slope*r*c.cross l h

variable [IsDomain R]

theorem first (nr : r≠0) (l : linear c.s c.b a r=0)
    (h : plane c.v c.f c.u a r w=0) (v : c.equation a r w=0) : c.short=0 := by
  have g:=c.scaled l h
  rw [v,mul_zero] at g
  exact (mul_eq_zero.mp g).resolve_right (pow_ne_zero _ nr)

theorem second (nr : r≠0) (l : linear c.s c.b a r=0)
    (h : plane c.v c.f c.u a r w=0)
    (v : c.equation a r w+c.c₅*w^2=0) : c.long=0 := by
  suffices g : c.long*r^2=0 from (mul_eq_zero.mp g).resolve_right (pow_ne_zero _ nr)
  unfold long
  linear_combination c.u*c.scaled l h +
    c.c₅*(c.delta*r+c.u*c.s*w)*c.cross l h+c.u^2*c.s^2*v

end Sample

end

end LineRibbon
