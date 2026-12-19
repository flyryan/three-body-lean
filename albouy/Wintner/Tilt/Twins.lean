module

public import Tilt.Full

/-! Algebraic restrictions at a double zero. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place
variable {F : Type} [Field F] [Algebra ℝ F] {P : Place F} {D : Derivation ℤ F F}
  {R w : F} {K : ℝ} {x y h u : P.k} {n : ℤ} {i j k : Edge F}

def cut (R : F) (i : Edge F) := R+i.h^2

theorem Turning.fixed (t : Turning D R i) :
    i.a^2 * i.A^2 * (cut R i)^3 = algebraMap ℝ F (i.μ^2) := by
  unfold cut Edge.a Edge.weight
  have h := t.nz
  rw [map_pow]
  field_simp
  linear_combination (norm := ring) -(algebraMap ℝ F i.μ)^2 *
    (i.d^4+i.d^2*(i.A^2*(R+i.h^2))+(i.A^2*(R+i.h^2))^2) * t.sh

namespace Vanishing

theorem cofactor (v : Vanishing P i x h) (t : Turning D R i)
    (hd : ∃ d, P.At i.d n d ∧ d ≠ 0) :
    ∃ z, P.At (cut R i) (2*n) z ∧ z ≠ 0 := by
  obtain ⟨d,e,ne⟩ := hd
  exact ⟨_,(e.sq.flip t.sh).divMul (v.a.pow0 2) (pow_ne_zero _ v.nz) (by omega),
    div_ne_zero (pow_ne_zero _ ne) (pow_ne_zero _ v.nz)⟩

theorem cut_deriv (v : Vanishing P i x h) (s : P.Ram D) (t : Turning D R i)
    (f : Vanishing P j y (-h)) (q : Turning D R j) :
    P.At (cut R i - cut R j) s.e (-4*h*(1+h^2)/((s.e:P.k)*s.u)) := by
  have z := (v.contact t).sub0 (f.contact q)
  refine (s.first z ?_ : P.At _ s.e (_ / ((s.e:P.k)*s.u)))
  rw [map_sub,map_add,map_add,add_sub_add_left_eq_sub]
  exact ((v.derivative t).sub (f.derivative q)).change (by ring)

theorem offset (v : Vanishing P i x h) (t : Turning D R i)
    (f : Vanishing P j y (-h)) (q : Turning D R j) (p : Pair i j) (g : Ground P) :
    ∃ b : ℝ, b ≠ 0 ∧ g.real b = x*y*(1-h^2) := by
  obtain ⟨b,hb,eq⟩ := p.dot
  refine ⟨b,hb,?_⟩
  have e := ((v.a.smul f.a).add ((v.b t).smul (f.b q))).eq (g.lift _) eq
  linear_combination -e

theorem apart (v : Vanishing P i x h) (t : Turning D R i)
    (f : Vanishing P j y (-h)) (q : Turning D R j) (p : Pair i j) (g : Ground P) :
    1-h^2 ≠ 0 := by
  obtain ⟨b,hb,e⟩ := v.offset t f q p g
  exact right_ne_zero_of_mul (e ▸ g.nz hb)

end Vanishing

namespace Match

theorem common (a : Match P i j n u) (v : Vanishing P i x h)
    (f : Vanishing P j y (-h)) (l : Motion D R w K i j k) (g : Ground P)
    (s : P.Ram D) (nh : h ≠ 0) : 2*n ≤ s.e := by
  obtain ⟨_,hi,-⟩ := v.cofactor l.first a.di
  obtain ⟨_,hj,-⟩ := f.cofactor l.second a.dj
  have nz := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-4:P.k) ≠ 0) nh)
    (v.nf l.first g)) s.rate_ne
  exact (hi.sub hj).le (v.cut_deriv s l.first f l.second) nz

theorem tensor (a : Match P i j n u) (v : Vanishing P i x h)
    (f : Vanishing P j y (-h)) (l : Motion D R w K i j k) (g : Ground P) :
    P.At (i.a+j.a+k.a - (i.b+j.b+k.b)) (-3*n) (2*u*(1-h^2)) ∧
    P.At (i.b+j.b+k.b) (-3*n) (2*u*h^2) := by
  have e := a.pos
  have k₀ := (v.no_third f l g).quiet g (n:=-3*n) (by omega)
  have b := (((v.row l.first a.ai).b.add (f.row l.second a.aj).b).add0 k₀.b).change
    (b:=2*u*h^2) (by ring)
  exact ⟨((((a.ai.add a.aj).add0 k₀.a).sub b)).change (by ring),b⟩

end Match
end Tilt
