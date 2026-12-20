import GenericMetric

/-! Only the constant square root of −1 is needed to split a
horizontal null direction. This lemma allows any such extension. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial
variable {F : Type} [Field F]

lemma outside_real (k : K →+* F) {i : F} (h : i^2= -1) (x : K) : i≠k x := by
  intro e
  apply no_i x
  apply k.injective
  rw [map_pow,←e,h,map_neg,map_one]

lemma right_line (k : K →+* F) {u : F} (out : ∀ x, u≠k x) {a : K} (n : a≠0) (b : K) :
    k a+u*k b≠0 := by
  intro e
  by_cases z : b=0
  · rw [z,map_zero,mul_zero,add_zero] at e
    exact (map_ne_zero_iff _ k.injective).mpr n e
  apply out (-a/b)
  rw [map_div₀,map_neg]
  apply (eq_div_iff ((map_ne_zero_iff _ k.injective).mpr z)).mpr
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

lemma nonreal_slope (k : K →+* F) {i : F} (h : i^2= -1)
    {a b d g : K} (r : g^2=a*d-b*b) (v : g≠0) (y : d≠0) :
    ∃ t : F, (∀ x, t≠k x) ∧ k a+2*k b*t+k d*t^2=0 := by
  have u := (map_ne_zero_iff _ k.injective).mpr y
  let t := (-k b+i*k g)/k d
  have m : t*k d= -k b+i*k g := div_mul_cancel₀ _ u
  refine ⟨t,?_,?_⟩
  · intro x e
    apply outside_real k h ((x*d+b)/g)
    rw [map_div₀,map_add,map_mul]
    apply (eq_div_iff ((map_ne_zero_iff _ k.injective).mpr v)).mpr
    rw [e] at m
    linear_combination -m
  · have q := congrArg k r
    rw [map_pow,map_sub,map_mul,map_mul] at q
    apply mul_left_cancel₀ u
    linear_combination (t*k d+k b+i*k g)*m+(k g)^2*h-q

namespace Data
variable (m : Data)

lemma determinant_root :
    ∃ g : K, g^2=(m.system.i+m.system.j)*(m.system.j+m.system.k)-
      (-m.system.j)*(-m.system.j) ∧ g≠0 := by
  have r : 0<Real.sqrt m.det := Real.sqrt_pos.mpr m.det_pos
  refine ⟨constants (Real.sqrt m.det),?_,const_nz r⟩
  rw [←map_pow,Real.sq_sqrt m.det_pos.le,m.det_eq,neg_mul_neg,System.det]
  ring

theorem factorial_over [CharZero F] (k : K →+* F) {i : F} (h : i^2= -1) (g c : F) :
    UniqueFactorizationMonoid (Three.hypersurface (surface (m.system.castT k)
      ((m.system.castL k) ⋆₃ (m.system.castL k)) g c)) := by
  obtain ⟨l,r,n⟩ := m.determinant_root
  obtain ⟨t,z,w⟩ := nonreal_slope k h r n m.system.njk
  rw [map_neg] at w
  apply (m.system.model k).factorial (m.generic_nx k) (m.generic_gram k) w _ _ g c
  · change k (m.system.i+m.system.j)+ -k m.system.j*t≠0
    rw [mul_comm,←map_neg]
    exact right_line k z m.system.nij _
  · rw [←map_dot,←map_dot]
    exact right_line k z (m.system.edge_nz _) _

#print axioms factorial_over
end Data
end
end Three.RealPhase
