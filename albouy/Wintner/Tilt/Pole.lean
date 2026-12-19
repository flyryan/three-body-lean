module

public import Tilt.Horizon

/-! A pole of R at the forced zero contradicts the corrected ratio equation. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place
variable {F : Type} [Field F] [Algebra ℝ F] {P : Place F} {D : Derivation ℤ F F}
  {R w : F} {K : ℝ} {r β u : P.k} {n m : ℤ} {i j k : Edge F}

theorem pole_shift (g : Ground P) (s : P.Ram D) (K : ℝ)
    (hh : P.At i.h (-s.e) ((s.e : P.k)*s.u)) (hv : P.At (R+i.h^2) m u)
    (mu : m ≠ 0) (ml : -2*s.e < m) (mh : m < 2*s.e) (nu : u ≠ 0) :
    ∃ a, P.At (i.h * excess D (R+i.h^2) (K-1) - 3 * D (R+i.h^2)*(1-i.h^2))
      (m-3*s.e) a ∧ a ≠ 0 := by
  have he := s.pos
  have y := g.singular (K-1) s hv mh
  have h₂ := (P.one.down (m:=2*(-s.e)) (by omega)).sub hh.sq
  have h₃ := (s.d hv).three.exact_mul h₂ (q:=m-3*s.e) (by omega)
  refine ⟨(s.e:P.k)*s.u*(m:P.k)*((m:P.k)+2*s.e)*s.u^2*u,
    ((hh.exact_mul y (q:=m-3*s.e) (by omega)).sub h₃).change (by ring),?_⟩
  have nn : (m:P.k)+2*s.e ≠ 0 := by exact_mod_cast (show m+2*s.e ≠ 0 by omega)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero s.rate_ne
    (Int.cast_ne_zero.mpr mu)) nn) (pow_ne_zero _ s.nz)) nu

set_option maxHeartbeats 800000 in
theorem Motion.pole_R (l : Motion D R w K i j k) (g : Ground P) (s : P.Ram D)
    (ha : P.At i.A 0 0) (hb : P.At i.B 0 β) (hd : P.At i.d 0 0) : False := by
  obtain ⟨nb,ae,hh,hr⟩ := pole_rate g s l.first ha hb hd
  have nr := neg_ne_zero.mpr (pow_ne_zero 2 s.rate_ne)
  have ne := s.pos
  obtain ⟨ja,jb,jc⟩ := l.left.pole_other l.first l.second g s ha hb hr nr
  obtain ⟨ka,kb,kc⟩ := l.right.pole_other l.first l.third g s ha hb hr nr
  obtain ⟨n,d,idn,hn,nd⟩ := hd.posLead l.first.nz
  have ω := g.weight idn nd
  have nω := div_ne_zero (neg_ne_zero.mpr (g.nz l.first.mass.ne')) (pow_ne_zero 3 nd)
  have ia : P.At i.a (2*s.e-3*n) _ := ω.exact_mul ae.sq (by omega)
  have ib : P.At i.b (-3*n) _ := ω.mul0 (hb.pow0 2)
  have nβ := mul_ne_zero nω (pow_ne_zero 2 nb)
  have ax := (ia.bound.add (ja.weaken (by omega))).add (ka.weaken (by omega))
  have bx := (ib.add0 (jb.down (by omega))).add0 (kb.down (by omega))
  have ab := ((ax.down (m:=-3*n) (by omega)).sub bx).change (zero_sub _)
  have opt := l.law.horizon g s hr nr bx nβ ab
  have nv := div_ne_zero nb s.rate_ne
  have vv := ((idn.sq.flip l.first.sh).divMul ae.sq (pow_ne_zero 2 nv)
    (q:=2*n-2*s.e) (by omega))
  obtain ⟨z,vz,nz⟩ := pole_shift g s K hh vv (by omega) (by omega) (by omega)
    (div_ne_zero (pow_ne_zero 2 nd) (pow_ne_zero 2 nv))
  have lhs := ia.exact_mul vz (q:=-n-3*s.e) (by omega)
  have nla := mul_ne_zero (mul_ne_zero nω (pow_ne_zero 2 nv)) nz
  have za := ((s.d hr).three.bound.mul ((ja.add ka).sub (jb.add kb))).down
    (m:=-n-3*s.e) (by omega)
  have zb := ((jc.add kc).mul (g.singular K s hr (by omega)).bound).down
    (m:=-n-3*s.e) (by omega)
  exact nla (lhs.eq ((za.sub zb).change (sub_zero _)) l.residual)

end Tilt
