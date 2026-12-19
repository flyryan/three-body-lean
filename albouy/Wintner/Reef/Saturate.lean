module

public import Reef.Ratios

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

/-- Admit quotients whenever both they and their numerator are regular at ξ=0
and the denominator has an image without zeros on a short enough punctured ray. -/
def Sat (R : Graph) : Graph := fun f g =>
  ∃ p y z, R p y ∧ Nonzero y ∧ R (p*f) z ∧ Same (y*g) z

variable {R : Graph} {b : ℂ} {f h : ps} {g k : TT}
namespace Sat
variable (u : Tape b R)
include u

lemma le : R ≤ Sat R := by
  intro a c v
  refine ⟨1,1,c,u.one,.one,?_,?_⟩
  · rwa [one_mul]
  · rw [one_mul];exact .refl _

lemma tape : Tape b (Sat R) := by
  refine ⟨fun r => le u _ _ (u.lit r),le u _ _ u.ind,?_,?_,?_,?_,?_,?_⟩
  · rintro f h g k ⟨p,y,z,a,m,v,e⟩ ⟨q,w,l,i,n,t,j⟩
    refine ⟨p*q,y*w,w*z+y*l,u.mul a i,m.mul n,?_,?_⟩
    · rw [mul_add,mul_comm p q,mul_assoc,mul_comm q p,mul_assoc p]
      exact u.add (u.mul i v) (u.mul a t)
    · rw [mul_add,mul_comm y w,mul_assoc,mul_comm w y,mul_assoc y]
      exact ((Same.refl w).mul e).add ((Same.refl y).mul j)
  · rintro f g ⟨p,y,z,a,m,v,e⟩
    exact ⟨p,y,-z,a,m,by rw [mul_neg];exact u.neg v,by rw [mul_neg];exact e.neg⟩
  · rintro f h g k ⟨p,y,z,a,m,v,e⟩ ⟨q,w,l,i,n,t,j⟩
    exact ⟨p*q,y*w,z*l,u.mul a i,m.mul n,by rw [mul_mul_mul_comm]; exact u.mul v t,
      by rw [mul_mul_mul_comm];exact e.mul j⟩
  · rintro f g ⟨p,y,z,a,m,v,e⟩
    obtain ⟨r,vr,hr⟩ := u.feed v
    obtain ⟨s,vs,hs⟩ := u.feed a
    refine ⟨(r*y-z*s)/(y*y),⟨p*p,y*y,r*y-z*s,u.mul a a,m.mul m,?_,?_⟩,
      (hr.div hs m).change (e.div m)⟩
    · rw [show p*p*δ f=δ (p*f)*p-(p*f)*δ p by
        rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul];ring]
      exact u.sub (u.mul vr a) (u.mul v vs)
    · intro c
      filter_upwards [m c] with t j
      exact mul_div_cancel₀ _ (mul_ne_zero j j)
  · rintro g ⟨p,y,z,a,m,v,e⟩
    rw [mul_zero] at v
    refine Same.cancel m ?_
    rw [mul_zero]
    exact e.trans (u.sound v)
  · rintro I h f ⟨g,p,y,z,a,m,v,e⟩ i j
    have pn : p≠0 := by
      intro q
      subst p
      exact ((m 0).and (u.sound a 0)).exists.elim fun _ d => d.1 d.2
    exact u.simple (h.mono (le u)) ⟨_,v⟩ (mul_ne_zero pn i) (h.mul ⟨_,le u _ _ a⟩ j)

lemma lift (h : Dom R (px*f)) : Dom (Sat R) f := by
  obtain ⟨g,k⟩ := h
  refine ⟨g/point b, px,point b,g,u.ind,point_nonzero b,k,?_⟩
  intro c
  filter_upwards [point_nonzero b c] with t j
  exact mul_div_cancel₀ _ j

end Sat

end Reef
