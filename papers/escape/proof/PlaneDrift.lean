import PlaneRaw

/-! A polynomial flow along a line admits no nonconstant
logarithmic derivative within the same polynomial ring. -/
namespace Three.ZPlane
noncomputable section
open Polynomial

variable {K E : Type*} [Field K] [Field E] {F : E → E}

def finite (d : Law F) := (track d).lines.map (evalRingHom 0)

lemma finite.affine (d : Law F) {x y : E} (h : F x=y) (k : F y=0) : x∈finite d :=
  ⟨_,(track d).shift_mem (x:=x) (u:=y) h k,by simp⟩

lemma finite.log [CharZero E] (d : Law F) {x y : E} (a : x∈finite d) (b : y∈finite d)
    (e : F x=x*y) : F x=0 := by
  obtain ⟨p,hp,v⟩ := a
  obtain ⟨q,hq,w⟩ := b
  change eval 0 p=x at v
  change eval 0 q=y at w
  have z : F (eval 0 p)=eval 0 (derivative p) := (track d).initial hp
  have eq : derivative p=p*q := by
    apply sub_eq_zero.mp
    apply (track d).initial_zero ((track d).lines.sub_mem ((track d).der_mem hp)
      ((track d).lines.mul_mem hp hq))
    rw [eval_sub,eval_mul,←z,v,w,e,sub_self]
  have k : derivative p=0 := by
    by_contra n
    exact (not_le.mpr (natDegree_derivative_lt
      (fun t => n (derivative_of_natDegree_zero t))))
      (natDegree_le_of_dvd ⟨q,eq⟩ n)
  rw [←v,z,k,eval_zero]

namespace Body
variable {k : Type*} [Field k] {P : Body K} {ι : k →+* K}
  {D : K[X] → K[X]} {φ : K[X] →+* E}

lemma Flow.polynomial (M : P.Model ι.range) (d : P.Flow ι.range D)
    (e : Law F) (l : ∀ x, F (φ x)=φ (D x)) :
    P.raw ι ≤ (finite e).comap φ := by
  have r := d.ray M e l
  apply raw_le
  · intro u h
    exact finite.affine e (show F (φ (C u))=0 by rw [l,d.base u h,map_zero]) e.zero
  · intro i
    fin_cases i
    · exact finite.affine e r.dx r.dt
    · exact finite.affine e r.dr (by rw [prodD e,r.dz,r.dt];ring)
    · exact finite.affine e r.dy (by rw [prodD e,e.neg,r.dz,r.ds];ring)
    · exact finite.affine e r.dd r.ds
  · exact finite.affine e r.dz e.zero

lemma Flow.log [CharZero K] (M : P.Model ι.range) (d : P.Flow ι.range D)
    {p q} (u : p∈P.raw ι) (v : q∈P.raw ι) (eq : D p=p*q) : D p=0 := by
  let E := FractionRing K[X]
  let ψ := algebraMap K[X] E
  have inj : Function.Injective ψ := IsFractionRing.injective _ _
  let : CharZero E := ⟨by
    intro m n e
    have g : (ψ.comp C) (m:K)=(ψ.comp C) (n:K) := by rw [map_natCast,map_natCast,e]
    exact Nat.cast_injective (R:=K) ((ψ.comp C).injective g)⟩
  have ker (r) : ψ r=0 ↔ (0 : K[X])∣r := by rw [map_eq_zero_iff ψ inj,zero_dvd_iff]
  obtain ⟨F,h,e⟩ := d.extend ker (by rw [d.law.zero])
  have a := d.polynomial M h e
  apply inj
  rw [map_zero,←e]
  exact finite.log h (x:=ψ p) (y:=ψ q) (a u) (a v) (by rw [e,eq,map_mul])

theorem Flow.normalize [CharZero K] (M : P.Model ι.range) (d : P.Flow ι.range D)
    {p : K[X]} (n : p≠0) (st : p∣D p) : ∃ a : K, a≠0 ∧ D (C a*p)=0 := by
  let : NormalizedGCDMonoid (Cart k) := Nonempty.some inferInstance
  obtain ⟨a,f,b,g,w⟩ := d.primitive M n st
  have h : C a*p∈P.raw ι := ⟨f,w⟩
  obtain ⟨q,eq⟩ := d.raw_closed _ h
  change Polynomial.map _ _=_ at eq
  have dvd := scale d.law st b
  rw [←eq,←w] at dvd
  obtain ⟨r,e⟩ := fraction.back M.table_injective g dvd
  refine ⟨a,b,d.log M h (q:=Polynomial.map (P.table ι) r) ⟨r,rfl⟩ ?_⟩
  rw [←eq,e,Polynomial.map_mul,w]

end Body
end
end Three.ZPlane
