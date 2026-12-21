module

public import LineRadial.Expand

@[expose] public section
namespace LineRadial
noncomputable section
open LineScale PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]


omit [CharZero K] in
lemma theta_three (t f : K⟦X⟧) :
    θ (t^3*f^2) = t^2*f*eq 3 t f := by
  rw [eq,show t^3=t*(t*t) by ring1,pow_two f,product_theta,product_theta,
     product_theta,product_theta]
  push_cast
  ring1

lemma nonsingular {t : K⟦X⟧} (t0 : coeff 0 t=1) : t≠0 :=
  fun h => zero_ne_one ((map_zero (coeff 0)).symm.trans (h ▸ t0 : coeff 0 (0:K⟦X⟧)=1))

lemma cubic {t f : K⟦X⟧} (t0 : coeff 0 t=1) (f0 : coeff 0 f=1) :
    t^3*f^2=1 ↔ eq 3 t f=0 := by
  constructor
  · intro z
    have h:=theta_three t f
    rw [z,zero_theta] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (mul_ne_zero (pow_ne_zero _ (nonsingular t0)) (nonsingular f0))
  · intro z
    refine theta_ext ?_ ?_
    · rw [theta_three,zero_theta,z,mul_zero]
    · rw [coeff_zero_eq_constantCoeff_apply] at t0 f0
      rw [map_mul,map_pow,map_pow,t0,f0,one_pow,one_pow,one_mul,map_one]

def fifth (t f : K⟦X⟧) := t^2*f^3

omit [CharZero K] in
lemma shift {t f : K⟦X⟧} (h : t^3*f^2=1) : t*fifth t f=f :=
  calc t*fifth t f = (t^3*f^2)*f := by rw [fifth];ring1
       _ = f := by rw [h,one_mul]

lemma eq_five {t f : K⟦X⟧} (t0 : coeff 0 t=1) (f0 : coeff 0 f=1)
    (h : t^3*f^2=1) : eq 5 t (fifth t f)=0 := by
  apply (mul_eq_zero.mp (show t*eq 5 t (fifth t f)=0 from ?_)).resolve_left
    (nonsingular t0)
  rw [←(cubic t0 f0).mp h]
  generalize gdef : fifth t f=g
  have e : t*g=f := gdef ▸ shift h
  rw [←e,eq,eq,product_theta]
  push_cast
  ring1

omit [CharZero K] in
lemma fifth_start {t f : K⟦X⟧} (t0 : coeff 0 t=1) (f0 : coeff 0 f=1) :
    coeff 0 (fifth t f)=1 := by
  rw [coeff_zero_eq_constantCoeff_apply] at t0 f0 ⊢
  rw [fifth,map_mul,map_pow,map_pow,t0,f0,one_pow,one_pow,one_mul]

omit [CharZero K] in
lemma tangent {t f dt df : K⟦X⟧} (h : t^3*f^2=1)
    (m : (3*t^2*dt)*f^2+t^3*(2*f*df)=0) :
    2*df = -3*(fifth t f)*dt := by
  apply sub_eq_zero.mp
  calc
    2*df - -3*fifth t f*dt = f*((3*t^2*dt)*f^2+t^3*(2*f*df)) +
        2*(1-t^3*f^2)*df := by rw [fifth];ring1
    _=0 := by rw [m,h];ring1

end

end LineRadial
