module

public import Tilt.Twins

/-! The first surviving order is below one derivative. Equality of the leading
coefficients then forces equality of the two unshared masses. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place
variable {F : Type} [Field F] [Algebra ℝ F] {P : Place F} {D : Derivation ℤ F F}
  {R w : F} {K : ℝ} {x y h u z : P.k} {n m : ℤ} {i j k : Edge F}

theorem Vanishing.displacement (v : Vanishing P i x h) (s : P.Ram D) (t : Turning D R i)
    (hv : P.At (cut R i) m z) (hm : m < s.e) :
    P.At (D R) (m-s.e) ((m:P.k)*s.u*z) := by
  have e := (s.d hv).subLater (v.derivative t) (by omega)
  simpa only [cut,map_add,add_sub_cancel_right] using e

theorem Vanishing.second (v : Vanishing P i x h) (s : P.Ram D) (t : Turning D R i)
    (hv : P.At (cut R i) m z) (hm : m < 2*s.e) :
    P.At (D (D R)) (m-2*s.e) ((m:P.k)*(m-s.e)*s.u^2*z) := by
  have p := v.slope.pow0 2
  have q := (((P.one.add p).two.smul (P.one.add p.three))).flip t.dd.symm
  have e := (s.dd hv).subLater q (by omega)
  simpa only [cut,map_add,add_sub_cancel_right] using e

theorem Match.less (a : Match P i j n u) (v : Vanishing P i x h)
    (f : Vanishing P j y (-h)) (l : Motion D R w K i j k) (g : Ground P)
    (s : P.Ram D) (nh : h ≠ 0) : 2*n < s.e := by
  have he := s.pos
  have hn := a.pos
  obtain hn'|hn' := (a.common v f l g s nh).lt_or_eq
  · exact hn'
  obtain ⟨d,hd,-⟩ := v.cofactor l.first a.di
  have r := v.shape l.first
  have h₂ := g.pole K r (v.second s l.first hd (by omega)) (by omega)
  obtain ⟨p,b,w₀,nb⟩ := P.lead l.law.wn
  obtain ⟨aa,bb⟩ := a.tensor v f l g
  have pb := (w₀.mul h₂).flip l.law.product
  have na := mul_ne_zero (by norm_num : (8:P.k) ≠ 0)
    (mul_ne_zero (mul_ne_zero (by norm_num : (2:P.k) ≠ 0) a.nz)
      (v.apart l.first f l.second l.left g))
  have low := pb.le aa.eight na
  exact (l.law.no_pole g s r (neg_ne_zero.mpr (pow_ne_zero _ nh))
    w₀ nb (by omega) bb (by omega)).elim

theorem Vanishing.constant (v : Vanishing P i x h) (t : Turning D R i) (g : Ground P)
    (ha : P.At i.a (-3*n) u) (hv : P.At (cut R i) (2*n) z) :
    u^2*x^2*z^3 = g.real (i.μ^2) := by
  have e := (ha.sq.mul0 (v.a.pow0 2)).exact_mul hv.cube (q:=0) (by omega)
  exact e.eq (g.lift _) t.fixed

theorem Match.tie (a : Match P i j n u) (v : Vanishing P i x h)
    (f : Vanishing P j y (-h)) (l : Motion D R w K i j k) (g : Ground P)
    (s : P.Ram D) (hm : 2*n < s.e) (hv : P.At (cut R i) (2*n) z) :
    P.At (cut R j) (2*n) z ∧ x^2 = y^2 ∧ i.μ^2 = j.μ^2 := by
  have hj : P.At (cut R j) (2*n) z := by
    have e := hv.sub0 ((v.cut_deriv s l.first f l.second).down hm)
    rwa [sub_sub_cancel] at e
  have ei := v.constant l.first g a.ai hv
  have ej := f.constant l.second g a.aj hj
  have e : i.L=j.L := by
    apply l.left.mono
    apply g.real.injective
    rw [map_mul,map_mul,← ei,← ej,← v.circle l.first g,← f.circle l.second g]
    ring
  have z₂ : x^2=y^2 := by
    apply mul_right_cancel₀ (v.nf l.first g)
    rw [v.circle l.first g,e,← f.circle l.second g,neg_sq]
  refine ⟨hj,z₂,g.real.injective ?_⟩
  rw [← ei,← ej,z₂]

end Tilt
