module

public import LineVary.Slice

@[expose] public section
namespace LineBuild
noncomputable section
open LineRadial LineVary PowerSeries Finset
variable {A : Type} [CommRing A]


/-- Specified reciprocals of the positive integers, so the construction
works in the polynomial ring without any fraction-field lift. -/
structure Bank (A : Type) [CommRing A] where
  unit : ℕ → A
  cancel (n : ℕ) : 0 < n → (n:A)*unit n=1

def Bank.ground (R : Type) [Field R] [CharZero R] : Bank R where
  unit n := (n:R)⁻¹
  cancel _ h := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h.ne')

def Bank.map {K : Type} [CommRing K] (b : Bank A) (f : A →+* K) : Bank K where
  unit n := f (b.unit n)
  cancel n h := by simpa only [map_mul,map_natCast,map_one] using congrArg f (b.cancel n h)

lemma Bank.mul_ext (b : Bank A) (n : ℕ) (h : 0 < n) {x y : A}
    (e : (n:A)*x=(n:A)*y) : x=y := by
  calc x = b.unit n*((n:A)*x) := by rw [←mul_assoc,mul_comm _ (n:A),b.cancel n h,one_mul]
       _ = y := by rw [e,←mul_assoc,mul_comm _ (n:A),b.cancel n h,one_mul]

lemma Bank.unique (b : Bank A) {x : A⟦X⟧}
    (e : θ x=0) (c : coeff 0 x=1) : x=1 := by
  apply PowerSeries.ext
  intro n
  rcases n.eq_zero_or_pos with h|h
  · rw [h,c,coeff_zero_one]
  · apply b.mul_ext n h
    rw [←theta,←theta,e,zero_theta]

lemma cubic {t f : A⟦X⟧} (b : Bank A) (t0 : coeff 0 t=1)
    (f0 : coeff 0 f=1) (e : LineRadial.eq 3 t f=0) : t^3*f^2=1 := by
  apply b.unique
  · calc
      θ (t^3*f^2)=t^2*f*LineRadial.eq 3 t f := by
        rw [LineRadial.eq,show t^3=t*(t*t) by ring1,pow_two f,product_theta,
          product_theta,product_theta,product_theta]
        push_cast
        ring1
      _ = 0 := by rw [e,mul_zero]
  · rw [coeff_zero_eq_constantCoeff_apply] at t0 f0 ⊢
    rw [map_mul,map_pow,map_pow,t0,f0,one_pow,one_pow,one_mul]

end

end LineBuild
