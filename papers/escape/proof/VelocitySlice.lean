import WideMetric

/-! Project the velocity variables onto the hyperplane given by the
first derivative of a position condition. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial

variable {E : Type} [Field E] {m : Data} {P : Ideal Phase} {φ : Phase →+* E}

def cov (φ : Phase →+* E) (b : Idx → domain) : Vel E →ₗ[E] E where
  toFun v := ∑ i, φ (C (b i))*v i
  map_add' v w := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' u v := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intros;ring

def retract (φ : Phase →+* E) (b : Idx → domain) (r : Vel E) : Idx → Poly E :=
  fun i => X i-(∑ j, C (φ (C (b j)))*X j)*C (r i)
def slice (φ : Phase →+* E) (b : Idx → domain) (r : Vel E) : Phase →+* Poly E :=
  eval₂Hom (C.comp (φ.comp C)) (retract φ b r)

variable {b : Idx → domain} {r : Vel E}

lemma slice_C (φ : Phase →+* E) (b : Idx → domain) (r : Vel E) (a : domain) :
    slice φ b r (C a)=C (φ (C a)) := eval₂Hom_C _ _ _
lemma slice_X (φ : Phase →+* E) (b : Idx → domain) (r : Vel E) (j) :
    slice φ b r (X j)=retract φ b r j := eval₂Hom_X' _ _ _

lemma slice_at (r : Vel E) {x : Vel E} (h : cov φ b x=0) (i) :
    eval x (slice φ b r (X i))=x i := by
  rw [slice_X,retract,map_sub,eval_X,map_mul,map_sum,eval_C]
  simp only [map_mul,eval_C,eval_X]
  change x i-cov φ b x*r i=x i
  rw [h,zero_mul,sub_zero]

lemma retract_lin (t : cov φ b r=1) : slice φ b r (lin b)=0 := by
  let v : Poly E := ∑ j, C (φ (C (b j)))*X j
  calc
    _ = v-v*C (cov φ b r) := by
      change _ = v-v*C (∑ i, φ (C (b i))*r i)
      rw [lin,map_sum,map_sum,Finset.mul_sum]
      conv_rhs => lhs;unfold v
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,slice_C,slice_X,retract,map_mul]
      unfold v
      ring
    _ = 0 := by rw [t,map_one,mul_one,sub_self]

lemma retract_weight (φ : Phase →+* E) (b : Idx → domain) (r : Vel E) (i) :
    Hom 1 (retract φ b r i) := by
  have h : Hom 1 (∑ j, C (φ (C (b j)))*X j:Poly E) := by
    exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun j _ =>
      (show Hom 1 (X j:Poly E) from isHomogeneous_X _ _).C_mul _)
  rw [retract,mul_comm]
  exact (show Hom 1 (X i:Poly E) from isHomogeneous_X _ _).sub (h.C_mul _)

lemma retract_point (ker : ∀ x, φ x=0 ↔ x∈P) (t : lin b∈P) (r : Vel E) :
    (eval (fun i => φ (X i))).comp (slice φ b r)=φ := by
  have z : cov φ b (fun i => φ (X i))=0 := by
    have k := (ker _).mpr t
    change (∑ i, φ (C (b i))*φ (X i))=0
    simpa only [lin,map_sum,map_mul] using k
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,slice_C,eval_C]
  · exact slice_at r z

lemma find_pivot (ker : ∀ x, φ x=0 ↔ x∈P) (nz : ∃ i, C (b i)∉P) :
    ∃ r, cov φ b r=1 := by
  obtain ⟨i,t⟩ := nz
  have h : φ (C (b i))≠0 := mt (ker _).mp t
  have k : cov φ b (dvect E i)=φ (C (b i)) := by
    change ∑ j, φ (C (b j))*dvect E i j=_
    cases i <;> simp [dvect]
  exact ⟨(φ (C (b i)))⁻¹ • dvect E i,by
    rw [map_smul,k,smul_eq_mul,inv_mul_cancel₀ h]⟩
end
end Three.RealPhase.Data
