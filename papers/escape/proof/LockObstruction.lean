import LockSmooth

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

/-! The branch test leaves one possible line. At the other pole
the second equation has determinant proportional to h(1+h²). -/

namespace Clock

variable {i : K →+* E} (L : Clock i D s r)
variable {h p q u v A W C Z : K}
include L

lemma second (nh : h^2+1≠0) (fc : C≠0)
    (e : D x=body s r (i h) (i p) 0 (i u) (i v) (i A) (i W) (i C) (i Z)) :
    p*((5*h^2-2)*u+7*h*v)=0 := by
  obtain ⟨P,d,b,U,y,z,k⟩:=L.point h
  have n : d≠0 := by rintro rfl; exact nh (by rw [←k];norm_num)
  have j:=L.charts
  have M : Radial P D s r h d :=
    ⟨j.law,by rw [b]; exact j.fixed,j.step,y,L.rad,n,L.vel,z,k⟩
  have t:=M.read p u v A W C Z (by rw [b];exact U.nz)
  rw [b] at t
  have g:=(mul_eq_zero.mp (t.cancel U j.law e)).resolve_left fc
  exact (div_eq_zero_iff.mp g).resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero _ n))

lemma obstruct [IsAlgClosed K] (nh : h^2+1≠0) (fh : h≠0)
    (fu : u≠0) (fv : v≠0) (fw : W≠0) (fc : C≠0)
    (e : D x=body s r (i h) (i p) (i q) (i u) (i v) (i A) (i W) (i C) (i Z)) :
    p=0 ∧ q=0 := by
  obtain ⟨rfl,k⟩:=L.first nh fh fv fw e
  rw [map_zero] at e
  have j:=L.second nh fc e
  have z : 3*(h^2+1)*u*p=0 := by linear_combination 7*k+2*j
  exact ⟨(mul_eq_zero.mp z).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) nh) fu),rfl⟩

end Clock

end
end Three.Locked
