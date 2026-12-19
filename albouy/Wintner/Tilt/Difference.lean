module

public import Tilt.Tied

/-! A second leading term obtained by subtracting squares. No branch signs enter. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place
variable {F : Type} [Field F] [Algebra ℝ F] {P : Place F} {D : Derivation ℤ F F}
  {R w : F} {K : ℝ} {x y h u z : P.k} {n : ℤ} {i j k : Edge F}

theorem matched_identity (f : Turning D R i) (t : Turning D R j)
    (eq : i.μ^2 = j.μ^2) :
    (i.a-j.a)*((i.a+j.a)*i.A^2*(cut R i)^3) =
      j.a^2 * ((j.A^2-i.A^2)*(cut R j)^3 -
        i.A^2*((cut R i-cut R j)*((cut R i)^2 + (cut R i)*(cut R j)+(cut R j)^2))) := by
  have e := f.fixed.trans ((congrArg (algebraMap ℝ F) eq).trans t.fixed.symm)
  linear_combination e

theorem squared_quiet (v : Vanishing P i x h) (f : Vanishing P j y (-h))
    (a : Turning D R i) (b : Turning D R j) (s : P.Ram D) (eq : x^2 = y^2) :
    P.Bound (j.A^2 - i.A^2) s.e := by
  have z := ((f.a.pow0 2).sub (v.a.pow0 2)).change (sub_eq_zero.mpr eq.symm)
  have d : P.Bound (D (j.A^2-i.A^2)) 0 := by
    simp only [map_sub,sq,D.leibniz,smul_eq_mul,a.dA,b.dA]
    have p := f.a.smul (f.b b)
    have q := v.a.smul (v.b a)
    exact ((p.add p).sub (q.add q)).bound
  simpa using s.intBound z d

set_option maxHeartbeats 900000 in
theorem Match.difference (a : Match P i j n u) (v : Vanishing P i x h)
    (f : Vanishing P j y (-h)) (l : Motion D R w K i j k) (g : Ground P)
    (s : P.Ram D) (hm : 2*n < s.e) (hv : P.At (cut R i) (2*n) z) (nz : z ≠ 0) :
    P.At (i.a-j.a) (s.e-5*n) (6*u*h*(1+h^2)/((s.e:P.k)*s.u*z)) := by
  have hn := a.pos
  obtain ⟨hj,eq,em⟩ := a.tie v f l g s hm hv
  have d := squared_quiet v f l.first l.second s eq
  have sum := (a.ai.add a.aj).change (b:=2*u) (by ring)
  have front := (sum.mul0 (v.a.pow0 2)).mul hv.cube
  have nf := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:P.k) ≠ 0)
      a.nz) (pow_ne_zero 2 v.nz)) (pow_ne_zero 3 nz)
  have diff := v.cut_deriv s l.first f l.second
  have tri := ((hv.sq.add (hv.exact_mul hj (by omega))).add hj.sq)
  have line := (v.a.pow0 2).smul (diff.mul tri)
  have hi := (d.mul hj.cube.bound).down (m:=s.e+2*(2*n)) (by omega)
  have rhs := a.aj.sq.mul (hi.sub line)
  have lhs := rhs.flip (matched_identity l.first l.second em).symm
  apply (lhs.mul_eq front nf (q:=s.e-5*n) (by omega)).change
  have nv := a.nz
  have nx := v.nz
  have ne : (s.e:P.k) ≠ 0 := Int.cast_ne_zero.mpr s.pos.ne'
  have nn := s.nz
  field_simp
  ring

theorem third_small (l : Motion D R w K i j k) (g : Ground P)
    (v : Vanishing P i x h) (f : Vanishing P j y (-h))
    (s : P.Ram D) (eq : x^2=y^2) : P.Bound k.c s.e := by
  have a : P.At k.A 0 (-(x+y)) := (v.a.add f.a).neg.flip
    (neg_eq_of_add_eq_zero_right l.sa)
  have b : P.At k.B 0 (-(h*x + -h*y)) := ((v.b l.first).add (f.b l.second)).neg.flip
    (neg_eq_of_add_eq_zero_right l.sb)
  have ab := (a.smul b).change (b:=0) (by linear_combination h * eq)
  have dab : P.Bound (D (k.A*k.B)) 0 := by
    rw [D.leibniz,smul_eq_mul,smul_eq_mul,l.third.dA,l.third.dB]
    exact ((a.smul a.neg).add (b.smul b)).bound
  obtain ⟨d,hd,nd⟩ := (v.no_third f l g).d
  have hh := (g.weight hd nd).bound.smul (s.intBound ab dab)
  simpa only [zero_add,mul_zero,Edge.c] using hh

end Tilt
