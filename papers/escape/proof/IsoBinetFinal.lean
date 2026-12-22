import IsoBinetClear

/-! The isosceles polar equations preclude a varying Riccati slope in any characteristic-zero field. -/
namespace Three.IsoBinet
noncomputable section
open IsoOrder
variable {E : Type*} [Field E] {D : E → E} {v z b R t κ c L w A q : E}


theorem rigid [CharZero E] (d : Law D) (dt : D t=0) (dk : D κ=0) (dl : D L=0)
    (a : 1-t^2≠0) (h : 1+κ≠0) (j : 10+κ≠0) (l : L≠0)
    (u : D (D v)= -2*D v*v) (p : D (D z)= -(1+2*D v)*z)
    (r : 2*R*(-D v)=L*(1-b)) (g : D (D R)+R=L*(1+κ*b))
    (s : (1+t^2*v^2+z^2)^3*b^2=64) : D v=0 := by
  by_contra n
  have nv : v≠0:=fun e=>n (e.symm ▸ d.zero)
  let c:=D v+v^2
  have k : D c=0:=constant d u
  have f : D v=c-v^2:=(add_sub_cancel_right _ _).symm
  have y : v^2-c= -D v:=by unfold c;ring
  let q:=(v^2-c)⁻¹
  have eq : q*(v^2-c)=1:=inv_mul_cancel₀ (by rw [y];exact neg_ne_zero.mpr n)
  have a₀ : 2*R=L*q*(1-b):=by
    apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one eq)
    rw [←y] at r
    linear_combination r-L*(1-b)*eq
  have o:=cleared d s (sweep d k f eq dl l g a₀)
  obtain ⟨w₁,w₂⟩:=inverse d f n
  have vw:=inv_mul_cancel₀ nv
  have e:=scale_balance d w₁ vw o
  have A : v⁻¹^2*(1+t^2*v^2+z^2)=v⁻¹^2+t^2+(v⁻¹*z)^2:=by
    field_simp
  rw [A] at e
  obtain ⟨x,j₁⟩:=pair d k f p
  obtain ⟨x₁,z₁⟩:=tilted d f n z
  exact no_branch d k dt dk w₁ w₂ f vw x j₁ x₁ z₁ a h j e

end
end Three.IsoBinet
