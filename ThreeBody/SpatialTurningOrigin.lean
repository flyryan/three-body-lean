module

public import ThreeBody.SpatialTurningSixty

/-! # Removing the factors that vanish at the special angle -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {l c d e k f g r : ℝ}

namespace Zero
variable {A : Type} [CommRing A]

def p (l b a x : A) := 112*l*x^3+36*b*x+189*a
def q (l b w u x : A) :=
  4*(-84*l*x^2+9*b)^3+81*28^3*w*(u-x)^2*x^3

def small (l d e k f g r : A) :=
  p l (g*(k+f*g)) (g*(d+e*g)^2) r
def large (l k f g r : A) :=
  q l (g*(k+f*g)) (g^3) g r

lemma first (h : Candidate l 0 d e k f g r) : small l d e k f g r=0 := by
  apply mul_left_cancel₀ (show -4*r^2≠0 by
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ h.hr.ne'))
  have hh := h.one
  simp only [Shape.fst,Shape.oct,Shape.quad] at hh
  unfold small p
  linear_combination hh

lemma second (h : Candidate l 0 d e k f g r) : large l k f g r=0 := by
  obtain ⟨L,hL,_,hb⟩ := h.witness
  have he : -84*l*r^2+9*(g*(k+f*g))= -28*r*L := by
    apply mul_left_cancel₀ h.hr.ne'
    simp only [Shape.V,Shape.quad] at hb
    linear_combination -hb
  rw [large,q,he]
  linear_combination (-28^3*r^3)*hL

/-- Blowing up g=t²s and r=t x separates the common zero at the origin.
The factor s can itself be t. -/
lemma scale_p (l d e k f t s a x : A) (ha : s*(d+e*(t^2*s))^2=t*a) :
    small l d e k f (t^2*s) (t*x)=t^3*p l (s*(k+f*(t^2*s))) a x := by
  unfold small p
  linear_combination 189*t^2*ha

lemma scale_q (l k f t s x : A) :
    large l k f (t^2*s) (t*x)=t^6*q l (s*(k+f*(t^2*s))) (t^5*s^3) (t*s) x := by
  unfold large q
  ring

end Zero

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact
