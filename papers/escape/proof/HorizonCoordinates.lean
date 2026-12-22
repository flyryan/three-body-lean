import HorizonRatios

/-! Independent variations in reciprocal coordinates. -/
namespace Three.Horizon
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable {H : Subring K} {a b : K} {m n : ℕ}


abbrev view (P : Body K) := reciprocal P P.x⁻¹
abbrev tableAt (P : Body K) (ι : k →+* K) := eval₂Hom ι (view P)
abbrev localAt (P : Body K) (ι : k →+* K) := first ι (view P)

lemma inv_rate (d : Law D) (n : x≠0) (l : D x= -(x*x*a)) : D x⁻¹=a := by
  have k := prodD d x x⁻¹
  rw [mul_inv_cancel₀ n,d.one,l] at k
  apply mul_left_cancel₀ n
  linear_combination -k+x*a*(mul_inv_cancel₀ n)

lemma ratio_rate (d : Law D) (n : x≠0) (l : D x⁻¹=a)
    (h : D y=x*(b-y*a)) : D (x⁻¹*y)=b := by
  rw [prodD d,l,h,inv_mul_cancel_left₀ n]
  ring

variable [CharZero K] (M : P.Model ι.range)
include M

lemma injective : Function.Injective (tableAt P ι) := by
  apply coordinate_injection
  intro z
  obtain ⟨D,d,k,x,r,y,t⟩ := M.free (-(P.x*P.x*ι (z 0))) (P.x*(ι (z 1)-P.r*ι (z 0)))
    (P.x*(ι (z 2)-P.y*ι (z 0))) (P.x*(ι (z 3)-P.d*ι (z 0)))
  have u := inv_rate d M.good.xx x
  refine ⟨D,d,fun a => k _ ⟨a,rfl⟩,?_⟩
  intro i
  fin_cases i
  · exact u
  · exact ratio_rate d M.good.xx u r
  · exact ratio_rate d M.good.xx u y
  · exact ratio_rate d M.good.xx u t

end
end Three.Horizon
