module

public import Tilt.Exchange
public import Mathlib.Basic.Real.Basic

/-! The differential identities needed from the physical motion. -/
@[expose] public section
noncomputable section
namespace Tilt

structure Edge (F : Type) where
  A : F
  B : F
  d : F
  L : ℝ
  μ : ℝ

variable {F : Type} [Field F] [Algebra ℝ F]

namespace Edge

variable (i : Edge F)
def weight := -algebraMap ℝ F i.μ / i.d^3
def a := i.weight * i.A^2
def b := i.weight * i.B^2
def c := i.weight * (i.A*i.B)
def h := i.B / i.A
def g := i.A / i.B

end Edge

structure Turning (D : Derivation ℤ F F) (R : F) (i : Edge F) : Prop where
  dA : D i.A = i.B
  dB : D i.B = -i.A
  norm : i.A^2 + i.B^2 = algebraMap ℝ F i.L
  pos : 0 < i.L
  mass : 0 < i.μ
  nz : i.d ≠ 0
  sq : i.d^2 = R*i.A^2 + i.B^2

structure Pair (i j : Edge F) : Prop where
  dot : ∃ p : ℝ, p ≠ 0 ∧ i.A*j.A + i.B*j.B = algebraMap ℝ F p
  det : ∃ p : ℝ, p ≠ 0 ∧ i.A*j.B - i.B*j.A = algebraMap ℝ F p
  mono : i.μ^2*j.L = j.μ^2*i.L → i.L = j.L

structure Law (D : Derivation ℤ F F) (R w : F) (K : ℝ) (a b c : F) : Prop where
  kill : Kills D ℝ
  high : 1 < K
  nz : R ≠ 0
  wn : w ≠ 0
  diff : R ≠ algebraMap ℝ F K
  spin : w * D R = 8*c/3
  curve : D (D R) = 8*(R - algebraMap ℝ F K) + 8*(a-b)/w
  size : 2*R*D (D w) + D R * D w + (8*algebraMap ℝ F K - 6*R)*w + 8*b = 0

structure Motion (D : Derivation ℤ F F) (R w : F) (K : ℝ) (i j k : Edge F) : Prop where
  law : Law D R w K (i.a+j.a+k.a) (i.b+j.b+k.b) (i.c+j.c+k.c)
  first : Turning D R i
  second : Turning D R j
  third : Turning D R k
  left : Pair i j
  right : Pair i k
  other : Pair j k
  sa : i.A+j.A+k.A=0
  sb : i.B+j.B+k.B=0

variable {i j k : Edge F} {D : Derivation ℤ F F} {R w : F} {K : ℝ}

theorem Pair.rev (p : Pair i j) : Pair j i := by
  obtain ⟨x,hx,ex⟩ := p.dot
  obtain ⟨y,hy,ey⟩ := p.det
  exact ⟨⟨x,hx,by rw [← ex]; ring⟩, ⟨-y,neg_ne_zero.mpr hy,by rw [map_neg,← ey]; ring⟩,
    fun e => (p.mono e.symm).symm⟩

theorem Motion.swap (s : Motion D R w K i j k) : Motion D R w K i k j :=
  ⟨by simpa only [add_right_comm] using s.law,
    s.first, s.third, s.second, s.right, s.left, s.other.rev,
    by rw [add_right_comm]; exact s.sa, by rw [add_right_comm]; exact s.sb⟩

theorem Motion.turn (s : Motion D R w K i j k) : Motion D R w K j k i :=
  ⟨by simpa only [add_assoc,add_comm,add_left_comm] using s.law,
    s.second, s.third, s.first, s.other, s.left.rev, s.right.rev,
    by rw [add_comm,← add_assoc]; exact s.sa, by rw [add_comm,← add_assoc]; exact s.sb⟩

namespace Turning
variable (t : Turning D R i)
include t

theorem nn : algebraMap ℝ F i.L ≠ 0 := (map_ne_zero _).mpr t.pos.ne'
theorem mu : algebraMap ℝ F i.μ ≠ 0 := (map_ne_zero _).mpr t.mass.ne'

theorem an : i.A ≠ 0 := by
  intro h
  have g := t.dA
  rw [h,map_zero] at g
  exact t.nn (by rw [← t.norm,← g,h]; ring)

theorem bn : i.B ≠ 0 := by
  intro h
  have g := t.dB
  rw [h,map_zero] at g
  exact t.an (neg_eq_zero.mp g.symm)

theorem nh : i.A^2*(1+i.h^2) = algebraMap ℝ F i.L := by
  rw [← t.norm, Edge.h]
  have := t.an
  field_simp

theorem sh : i.d^2 = i.A^2*(R+i.h^2) := by
  rw [t.sq,Edge.h]
  have := t.an
  field_simp

theorem dh : D i.h = -(1+i.h^2) := by
  rw [Edge.h, D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, t.dA,t.dB]
  have := t.an
  field_simp
  ring

theorem dg : D i.g = 1+i.g^2 := by
  rw [Edge.g, D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul,t.dA,t.dB]
  have := t.bn
  field_simp
  ring

theorem bh : i.b = i.a*i.h^2 := by
  rw [Edge.b,Edge.a,Edge.h]
  have := t.an
  field_simp

theorem ch : i.c = i.a*i.h := by
  rw [Edge.c,Edge.a,Edge.h]
  have := t.an
  field_simp

theorem ag : i.a = i.b*i.g^2 := by
  rw [Edge.a,Edge.b,Edge.g]
  have := t.bn
  field_simp

theorem cg : i.c = i.b*i.g := by
  rw [Edge.c,Edge.b,Edge.g]
  have := t.bn
  field_simp

end Turning
end Tilt
