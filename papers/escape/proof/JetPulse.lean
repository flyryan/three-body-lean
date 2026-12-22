import Line
import Infinity
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! The local equation at a single distance root, transported to a free line.
The obstruction at infinity is checked after clearing both denominators. -/
namespace Three.Jet
noncomputable section
open Polynomial
variable {F : Type*} [Field F] (J : Jet F) {p d : F[X]}
  {a b x y z : F}

def arc (x y z : F) := C (z/2)*X^2 + C y*X + C x

lemma arc_eval : (arc x y z).eval 0=x := by simp [arc]
lemma arc_der [CharZero F] : derivative (arc x y z)=C y+C z*X := by
  have e : C (z/2)*2=C z := by rw [←map_ofNat (C : F →+* F[X]) 2,←map_mul,div_mul_cancel₀ _ (by norm_num : (2:F)≠0)]
  simp only [arc,map_add,derivative_mul,derivative_X,derivative_C,derivative_pow,
    Nat.cast_ofNat,map_ofNat,zero_mul,mul_one,zero_add,add_zero]
  rw [←mul_assoc,e]
  ring

lemma arc_degree [CharZero F] (nz : z≠0) : (arc x y z).natDegree=2 :=
  natDegree_quadratic (div_ne_zero nz (by norm_num))

lemma arc_mem [CharZero F] (h : J.atPair x y) (k : J.atPair y z) (l : J.atPair z 0) :
    arc x y z∈J.lines := by
  apply J.follows_cons
  · simpa [start,arc_eval,arc_der] using h
  · rw [arc_der];exact J.shift_mem k l

lemma initial (h : p∈J.lines) : J.atPair (p.eval 0) ((derivative p).eval 0) :=
  (show J.follows p from h) 0

lemma cross_derivative (hp : p∈J.lines) (hd : d∈J.lines)
    (e : p.eval 0=x*d.eval 0) (dx : J.atPair x y) :
    ((derivative p)*d-p*(derivative d)).eval 0=y*(d.eval 0*d.eval 0) := by
  have k := J.initial hp
  rw [e] at k
  have t := J.unique k (J.mul dx (J.initial hd))
  rw [eval_sub,eval_mul,eval_mul,t,e]
  ring

lemma no_second [CharZero F] (q : F[X]) (hq : q∈J.lines) (quad : q.natDegree=2)
    (ha : a∈J.ratios) (da : J.atPair a b)
    (force : 2*q.eval 0*b-(derivative q).eval 0*a=2*x)
    (h : J.atPair x y) (k : J.atPair y z) (l : J.atPair z 0) :
    z=0 := by
  obtain ⟨p,hp,d,hd,nd,e⟩ := ha
  have n : d≠0 := fun t => nd (by rw [t,eval_zero])
  by_contra nz
  refine FreeLine.no_quadratic_primitive q p d (arc x y z) quad n ?_ (arc_degree nz)
  have c : C (2:F) ∈ J.lines := J.c_mem (by simpa only [one_add_one_eq_two] using J.cadd J.one J.one)
  apply sub_eq_zero.mp
  apply J.initial_zero
    (J.lines.sub_mem (J.lines.sub_mem (J.lines.mul_mem (J.lines.mul_mem c hq)
      (J.lines.sub_mem (J.lines.mul_mem (J.der_mem hp) hd)
        (J.lines.mul_mem hp (J.der_mem hd))))
      (J.lines.mul_mem (J.lines.mul_mem (J.der_mem hq) hp) hd))
      (J.lines.mul_mem (J.lines.mul_mem c (J.arc_mem h k l)) (J.lines.mul_mem hd hd)))
  rw [eval_sub,eval_sub,eval_mul,eval_mul,eval_C,J.cross_derivative hp hd e da,
    eval_mul,eval_mul,e,eval_mul,eval_mul,eval_C,arc_eval,eval_mul]
  linear_combination (d.eval 0)^2*force

lemma constant_square [CharZero F] [IsAlgClosed F] {u w : V F} (good : Good u w)
    (hq : qline u w∈J.lines) (ha : a∈J.ratios)
    (c : J.atPair ((u ⋆₃ u)*(a*a)) 0) : a=0 := by
  by_contra ne
  let b := (u ⋆₃ u)*(a*a)
  have nb : b≠0 := mul_ne_zero good.1 (mul_ne_zero ne ne)
  have v : u ⋆₃ u*a∈J.ratios := J.ratios.mul_mem
    (qzero u w ▸ J.line_ratio hq) ha
  obtain ⟨r,s,ns,e⟩ := J.square_on_line (J.lines.mul_mem hq (J.c_mem c)) v
    (by rw [eval_mul,qzero,eval_C];ring)
  obtain ⟨t,_,_,_,_,ht,_⟩ := qroots good
  have z := root_odd (p:=qline u w) (by rw [qeval];exact ht) (qsimple good ht) ns e
  rw [eval_C] at z
  exact nb z

#print axioms no_second
#print axioms constant_square
end
end Three.Jet
