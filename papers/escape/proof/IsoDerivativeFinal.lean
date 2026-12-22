import IsoDerivativeScale

/-! Time differentiation of every rational coefficient on the distance cover. -/
namespace Three.IsoDerivative
noncomputable section
open ZPlane LinePole LineField Polynomial LineChart IsoTransport
variable {K L : Type*} [Field K] [Field L] [CharZero L] {j : K →+* L} {i : FieldOf K →+* L}
  {ρ : FieldOf (FieldOf K) →+* L} {T z q p a : L} {F : L → L} {δ : FieldOf K → FieldOf K}
  {D Z : FieldOf (FieldOf K) → FieldOf (FieldOf K)} {A : FieldOf (FieldOf K)}


theorem chart_value (l : Law F) (m : q≠0) (hz : F z = 2*q)
    (hx : F (z*ρ A) = 2*p) (s : Z A=0) :
    IsoTransport.scaled F z q (ρ (D A)) (ρ A) =
      ρ (IsoResidue.along D Z A A) + p/q*ρ (D A) := by
  rw [prodD l,hz] at hx
  rw [IsoTransport.scaled,IsoResidue.along,s,mul_zero,zero_sub,map_neg,map_mul]
  field_simp
  linear_combination ρ (D A)*hx

theorem coeff (b : Placed j T z i ρ) (d : Scale K δ) (l : Law F)
    (fix : ∀ c, F (j c)=0) (m : q≠0) (hz : F z=2*q)
    (t : LineField.Chart (put (FieldOf K)) D Z δ) (n : D A≠0) (s : Z A=0)
    (hx : F (z*ρ A) = 2*p) (u : FieldOf (FieldOf K)) :
    IsoTransport.scaled F z q (ρ (D A)) (ρ u) =
      ρ (IsoResidue.along D Z A u) + p/q*ρ (D u) := by
  have v : Rule ρ (IsoTransport.scaled F z q (ρ (D A)) ∘ ρ) :=
    (l.scale (z*ρ (D A)/(2*q))).pre ρ
  have y : Law (IsoResidue.along D Z A) := IsoResidue.law t.dx t.dy
  have w : Rule ρ (fun u => ρ (IsoResidue.along D Z A u) + p/q*ρ (D u)) :=
    (y.post ρ).plus ((t.dx.post ρ).scale (p/q))
  apply unique_at v w t n (chart_value l m hz hx s) _ u
  intro c
  rw [Function.comp_apply,b.upper,lower b d l fix m hz,IsoResidue.along]
  have r : D (scalar (FieldOf K) c) = 0 := (t.value c).1
  have e : Z (scalar (FieldOf K) c) = scalar (FieldOf K) (δ c) := (t.value c).2
  rw [r,e,mul_zero,sub_zero,map_mul,b.upper,map_zero,mul_zero,add_zero]

end
end Three.IsoDerivative
