import RealPiece

/-! An equation in positions alone induces an equation on directions
of the plane normal. A nonzero Cartesian equation gives a nonzero
normal equation for suitable constant test vectors. -/
namespace Three.RealPhase.Data.Restriction
noncomputable section
open MvPolynomial
abbrev Normals := MvPolynomial (Fin 3) ℝ
def inNormal (a b : V ℝ) : R →+* Normals :=
  eval₂Hom C (pack ((C ∘ a) ×₃ X) ((C ∘ b) ×₃ X))
def atArea : Normals →+* R := eval₂Hom C (Xd ×₃ Yd)
lemma eval_normal (a b n : V ℝ) (f : R) :
    eval n (inNormal a b f)=eval (pack (a ×₃ n) (b ×₃ n)) f := by
  have e : (eval n).comp (inNormal a b)=eval (pack (a ×₃ n) (b ×₃ n)) := by
    apply MvPolynomial.ringHom_ext
    · intro t
      rw [RingHom.comp_apply,inNormal,eval₂Hom_C,eval_C,eval_C]
    · intro i
      rw [RingHom.comp_apply,inNormal,eval₂Hom_X',eval_X]
      have eq (w : V ℝ) : eval n ∘ ((C ∘ w) ×₃ X)=w ×₃ n := by
        rw [map_cross,show eval n ∘ (C ∘ w)=w from funext fun _ => eval_C _,
          show eval n ∘ X=n from funext fun _ => eval_X _]
      cases i with | inl j => exact congrFun (eq a) j | inr j => exact congrFun (eq b) j
  exact DFunLike.congr_fun e _

lemma eval_area (x y : V ℝ) (F : Normals) :
    eval (pack x y) (atArea F)=eval (x ×₃ y) F := by
  have e : (eval (pack x y)).comp atArea=eval (x ×₃ y) := by
    apply MvPolynomial.ringHom_ext
    · intro t
      rw [RingHom.comp_apply,atArea,eval₂Hom_C,eval_C,eval_C]
    · intro i
      rw [RingHom.comp_apply,atArea,eval₂Hom_X',eval_X]
      have k : eval (pack x y) ∘ (Xd ×₃ Yd)=x ×₃ y := by
        rw [map_cross,show eval (pack x y) ∘ Xd=x from funext fun _ => eval_X _,
          show eval (pack x y) ∘ Yd=y from funext fun _ => eval_X _]
      exact congrFun k i
  exact DFunLike.congr_fun e _

lemma clear_pair {f : R} (p : f≠0) :
    ∃ x y : V ℝ, x ×₃ y≠0 ∧ eval (pack x y) f≠0 := by
  have kn : ∃ i, (Xd ×₃ Yd) i≠0 := by
    by_contra! z
    exact noncol (funext z)
  obtain ⟨i,h⟩ := kn
  have w : ∃ v, eval v (f*(Xd ×₃ Yd) i)≠0 := by
    by_contra! k
    exact mul_ne_zero p h (MvPolynomial.funext fun v => by rw [k,map_zero])
  obtain ⟨v,k⟩ := w
  let x : V ℝ := fun j => v (.inl j)
  let y : V ℝ := fun j => v (.inr j)
  have a : v=pack x y := by funext j;cases j <;> rfl
  rw [map_mul] at k
  refine ⟨x,y,?_,by rw [←a];exact left_ne_zero_of_mul k⟩
  have g : eval v ∘ (Xd ×₃ Yd)=x ×₃ y := by
    rw [map_cross,show eval v ∘ Xd=x from funext fun _ => eval_X _,
      show eval v ∘ Yd=y from funext fun _ => eval_X _]
  intro z
  exact (right_ne_zero_of_mul k) (congrFun (g.trans z) i)

lemma recover {x n : V ℝ} (k : n≠0) (e : n ⋆₃ x=0) :
    ∃ w, w ×₃ n=x := by
  refine ⟨(n ⋆₃ n)⁻¹ • (n ×₃ x),?_⟩
  rw [scaled_cross,cross_double,e,zero_smul,sub_zero,smul_smul,
    inv_mul_cancel₀ (norm_positive k).ne',one_smul]

lemma visible_normal {f : R} (n : f≠0) : ∃ a b, atArea (inNormal a b f)≠0 := by
  obtain ⟨x,y,g,k⟩ := clear_pair n
  obtain ⟨a,p⟩ := recover g (cross_dot_l x y)
  obtain ⟨b,q⟩ := recover g (cross_dot_r x y)
  refine ⟨a,b,fun t => k ?_⟩
  have u := eval_area x y (inNormal a b f)
  rw [t,map_zero,eval_normal,p,q] at u
  exact u.symm

lemma shear (x y v : V ℝ) (t : ℝ) :
    v ×₃ (t • (x ×₃ y))=(t*(v ⋆₃ y)) • x + (-(t*(v ⋆₃ x))) • y := by
  rw [cross_scaled,double_cross,smul_sub,smul_smul,smul_smul,neg_smul,sub_eq_add_neg]

#print axioms visible_normal
end
end Three.RealPhase.Data.Restriction
