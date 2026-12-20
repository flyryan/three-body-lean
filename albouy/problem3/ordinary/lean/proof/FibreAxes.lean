import Exterior
import Line
import Coordinates

/-! A fixed frame on a moving plane. The generic normal is
nonisotropic. Its direction is fixed under every infinitesimal
change of the two position vectors within the plane. -/
namespace Three.RealPhase.Fibre
noncomputable section

structure Axes (E : Type) [Field E] where
  n : V E
  e : V E
  f : V E
  j : E
  nn : n ⋆₃ n=1
  ee : e ⋆₃ e=1
  ff : f ⋆₃ f=1
  ne : n ⋆₃ e=0
  nf : n ⋆₃ f=0
  ef : e ⋆₃ f=0
  orient : e ×₃ f=n
  jj : j*j= -1
  rigid : ∀ Z : E → E, Law Z → Z ∘ n=0 → Z ∘ e=0 ∧ Z ∘ f=0 ∧ Z j=0

variable {E : Type} [Field E] {n x y : V E} {Z : E → E}

lemma tangent_axis [CharZero E] (s : n ⋆₃ n=1) :
    ∃ i, (n ×₃ unit i) ⋆₃ (n ×₃ unit i)≠0 := by
  by_contra! h
  have t (i : Fin 3) : (n i)^2=1 := by
    have a := h i
    rw [cross_sq,s,dot_unit,dot_unit] at a
    simpa [unit] using (sub_eq_zero.mp a).symm
  have w := t 0
  have u := t 1
  have v := t 2
  unfold dot3 at s
  rw [←sq,←sq,←sq,w,u,v] at s
  norm_num at s

lemma normalized [IsAlgClosed E] (k : x ⋆₃ x≠0) :
    ∃ a : E, (a • x) ⋆₃ (a • x)=1 := by
  obtain ⟨a,h⟩ := IsAlgClosed.exists_pow_nat_eq (x ⋆₃ x)⁻¹ (show 0<2 by decide)
  exact ⟨a,by rw [mul_dot,dot_mul,←mul_assoc,←sq,h,inv_mul_cancel₀ k]⟩

lemma normalize_fixed [CharZero E] (z : Law Z) (r : Z ∘ x=0) {a : E}
    (t : (a • x) ⋆₃ (a • x)=1) : Z ∘ (a • x)=0 := by
  have e := congrArg Z t
  rw [dif_sq z,dif_smul z,r,smul_zero,add_zero,dot_mul,z.one] at e
  have u : (a • x) ⋆₃ x≠0 := fun b => one_ne_zero (by
    rw [←t,dot_mul,b,mul_zero])
  have v := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by norm_num))).resolve_right u
  rw [dif_smul z,r,v,smul_zero,zero_smul,zero_add]

lemma unit_fixed (z : Law Z) (i) : Z ∘ unit i=0 := by
  funext l
  simp only [Function.comp_apply,unit,Pi.zero_apply]
  split <;> first | exact z.zero | exact z.one

end
end Three.RealPhase.Fibre
