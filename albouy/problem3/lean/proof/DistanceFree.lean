import VelocityHeight

/-! Removing only the orientation of angular momentum retains the
energy and scale. All rotation-invariant position equations descend. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
variable {m : Data} {P : Ideal Phase} {h : ℝ} {ℓ : V ℝ}

theorem rotation_free (p : P.IsPrime) (ht : P.height≤5) (l : ℓ≠0)
    (a : m.joint h ℓ≤P) (st : m.Invariant P)
    {b : domain} (k : m.isotropic (C b)) (v : C b∈P) : b=0 := by
  obtain ⟨e,w⟩ := joint_le.mp a
  obtain ⟨U,W,d,r,f⟩ := Stage.drop_angles p p l w le_rfl
  have bound : U.height≤3 := by
    have t := d.height.trans ht
    rw [show (5:ℕ∞)=3+↑(2:ℕ) by norm_num] at t
    exact (ENat.add_le_add_iff_right (by simp)).mp t
  have hor := radial_horizontal d.prime bound (d.sub (f _ e (m.energy_fixed h))) (d.sub r)
    (norm_positive l).ne' (d.stable st)
  exact Classical.byContradiction (fun n => hor b n (d.sub (f _ v k)))

lemma Turns.vector {i j : Fin 3} {D : Phase → Phase} {x : V Phase}
    (a : Turns D i j x) : D ∘ x=x j • unit i-x i • unit j := by
  funext k
  by_cases u : k=i
  · subst k
    by_cases v : i=j
    · subst j
      have t : x i=0 := by
        have y : 2*x i=0 := by rw [two_mul,←eq_neg_iff_add_eq_zero];exact a.first.symm.trans a.second
        exact (mul_eq_zero.mp y).resolve_left (two_ne_zero (α:=Phase))
      rw [Function.comp_apply,a.first,t,sub_self];rfl
    · simp [a.first,unit,Ne.symm v]
  by_cases v : k=j
  · subst k
    simp [a.second,unit,Ne.symm u]
  simp [a.rest k u v,unit,Ne.symm u,Ne.symm v]

lemma root_fixed (m : Data) (e) : m.isotropic (rootVar e) := by
  intro i j D g
  have t := congrArg D (root_square e)
  rw [prodD g.change.law,dif_dot g.change.law,(g.pos e).vector,
    sub_dot,dot_sub,mul_dot,mul_dot,dot_mul,dot_mul,unit_dot,unit_dot,dot_unit,dot_unit] at t
  have z : 2*rootVar e*D (rootVar e)=0 := by linear_combination t
  exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (two_ne_zero (α:=Phase)) (root_unit e).ne_zero)

abbrev SidePoly := MvPolynomial Edge ℝ
def sideMap : SidePoly →+* Phase := eval₂Hom sc rootVar
def sideIn : SidePoly →+* domain := eval₂Hom (pos.comp C) ρ

lemma side_eq (F : SidePoly) : sideMap F=C (sideIn F) := by
  have e : sideMap=C.comp sideIn := by
    apply MvPolynomial.ringHom_ext
    · intro c;rw [sideMap,eval₂Hom_C,RingHom.comp_apply,sideIn,eval₂Hom_C];rfl
    · intro i;rw [sideMap,eval₂Hom_X',RingHom.comp_apply,sideIn,eval₂Hom_X'];rfl
  exact DFunLike.congr_fun e F

lemma side_fixed (m : Data) (F : SidePoly) : m.isotropic (sideMap F) := by
  intro i j D d
  induction F using MvPolynomial.induction_on with
  | C a => rw [sideMap,eval₂Hom_C,d.const]
  | add f g u v => rw [map_add,d.change.law.add,u,v,zero_add]
  | mul_X f k u =>
    rw [map_mul,prodD d.change.law,u,zero_mul,zero_add,show sideMap (X k)=rootVar k from
      eval₂Hom_X' _ _ _,m.root_fixed k d,mul_zero]

lemma eval_sides {q : Point} (a : Apart q) (F : SidePoly) :
    value a (sideIn F)=eval (dist q) F := by
  have e : (value a).comp sideIn=eval (dist q) := by
    apply MvPolynomial.ringHom_ext
    · intro c;rw [RingHom.comp_apply,sideIn,eval₂Hom_C,eval_C];exact value_line a c
    · intro i;rw [RingHom.comp_apply,sideIn,eval₂Hom_X',value_ρ,eval_X]
  exact DFunLike.congr_fun e F
end
end Three.RealPhase.Data
