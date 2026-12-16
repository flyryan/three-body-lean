module

public import ThreeBody.SpatialTurningPairs

/-! # Two polynomial conditions on the gravitational strengths -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {l c d e k f g r : ℝ}

namespace Shape
variable {A : Type} [CommRing A]

def oct (c r : A) := (r+c)*(5*c-4*r)^2
def quad (c r : A) := 35*c^2-20*r*c-28*r^2
def U (l c d e g r : A) := 4*l*oct c r+27*g*(d+e*g)^2
def V (l c k f g r : A) := 3*l*quad c r+9*g*(k+f*g)

/-- The first constraint removes the unknown pair scale. -/
def fst (l c d e k f g r : A) := (l*oct c r+27*g*(d+e*g)^2)*quad c r-9*g*(k+f*g)*oct c r

/-- A combination of the two angular equations cancels the cubic term.
This retains a nonzero leading term at the specialization g = 0. -/
def mix (c r : A) := 175*c^3+35*c^2*r-248*c*r^2
def blend (l c d e k f g r : A) := 7*U l c d e g r+4*r*V l c k f g r
def snd (l c d e k f g r : A) :=
  4*r^3*blend l c d e k f g r^3-81*g^3*(g-r)^2*mix c r^3

lemma expand (c r : A) : mix c r=7*oct c r+4*r*quad c r := by
  unfold mix oct quad
  ring

end Shape
open Shape

/-- The hidden variables are the total and exterior gravitational
strengths. The witness is the total strength times the squared pair
scale. The linear equations remain valid at every angular zero. -/
structure Candidate (l c d e k f g r : ℝ) : Prop where
  hr : 0<r
  hg : r<g
  witness : ∃ L : ℝ, 4*L^3=81*g^3*(g-r)^2 ∧
    L*oct c r=r*U l c d e g r ∧ L*quad c r=r*V l c k f g r

variable (h : Candidate l c d e k f g r)
include h

lemma Candidate.one : Shape.fst l c d e k f g r=0 := by
  obtain ⟨L,_,ha,hb⟩ := h.witness
  apply mul_left_cancel₀ h.hr.ne'
  unfold Shape.fst
  unfold Shape.U at ha
  unfold Shape.V at hb
  linear_combination oct c r * hb - quad c r * ha

lemma Candidate.two : Shape.snd l c d e k f g r=0 := by
  obtain ⟨L,hL,ha,hb⟩ := h.witness
  have he : r*blend l c d e k f g r=L*mix c r := by
    rw [blend,Shape.expand]
    linear_combination -7*ha-4*r*hb
  rw [Shape.snd,mul_assoc,←mul_pow,he,mul_pow,←mul_assoc,hL,sub_self]

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact
