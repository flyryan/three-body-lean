module

public import EqualStep.LevelScale
public import EqualStep.LevelBoth

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

namespace Level
open Clear

set_option maxRecDepth 40000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096

private lemma swap (A B U V Y m w : ℝ) (a : A+m*B=0) (b : U+(m*V+w*Y)=0) :
    A*V-U*B=w*(B*Y) := by
  rw [eq_neg_of_add_eq_zero_left a,eq_neg_of_add_eq_zero_left b]
  ring

/-- No division by a coefficient of rows seven or eight. -/
theorem consequence (k : Trial a w t r) (e : a≠0) (q : cutP t r≠0) :
    eval t r j6v00=0 ∧ eval t r pen=0 ∧ eval t r last=0 := by
  obtain ⟨i,j⟩:=points (m:=34) (2^520) (by decide) t r
  have u:=stage7 k e q
  have v:=stage8 k e q
  have c : Sound panel [t,r] (neg (coeff j7v00)) (a^2*eval t r j7v10) :=
    (i.mat j j7v00).minus.congr (neg_eq_of_add_eq_zero_right u)
  have d:=i.mat j j7v10
  have l:=i.mat j j8v01
  have m:=i.mat j lifted
  have f:=m.eq (((i.mat j j7v00).multiply (i.mat j j8v10)).diff
    ((i.mat j j8v00).multiply d)) c8
  have g:=m.congr (f.trans (swap _ _ _ _ _ _ _ u v))
  refine ⟨stage6 k e q,?_,?_⟩
  · have y:= (semi_ok i j d l c g j9v00 j9v10 j9v01 j9v20 j9v11).eq
      ((i.mat j pen).scaleBy penScalar) c9
    rw [stage9 k e q,mul_zero] at y
    exact (mul_eq_zero.mp y.symm).resolve_left (by norm_num [penScalar])
  · have e' : Sound panel [t,r] linear (a^2*(eval t r j7v10*eval t r j8v01)) := by
      have y:=((i.mat j j7v00).multiply l).minus
      apply y.congr
      rw [←neg_mul,neg_eq_of_add_eq_zero_right u,mul_assoc]
    have y:= (scale_ok i j (d.multiply l) e' g j10v00 j10v10 j10v01 j10v20 j10v11 j10v02).eq
      ((i.mat j last).scaleBy lastScalar) c10
    rw [stage10 k e q,mul_zero] at y
    exact (mul_eq_zero.mp y.symm).resolve_left (by norm_num [lastScalar])

theorem impossible (k : Trial a w t r) (e : a≠0) (q : cutP t r≠0)
    (h : 0<r) (b : r≠1) : False := by
  obtain ⟨f,g,w⟩:=consequence k e q
  exact Both.apart h b f g w

end Level

end EqualStep.Pack
