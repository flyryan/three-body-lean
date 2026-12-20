import MassFrame

/-! A complex horizontal null direction can be written with momenta
P=Z, Q=t Z, where Z=x+t y and a+2 b t+d t²=0. -/
namespace Three.MassFrame
noncomputable section
open MvPolynomial RealPhase.Data
variable {E : Type} [Field E] {T : Poly E} {L' : V (Poly E)}
    {x y : V E} {M : MassFrame E}

def vector (M : MassFrame E) (x y : V E) (t : E) :=
  M.vel (x+t • y) (t • (x+t • y))

lemma vector_fixed (M : MassFrame E) (x y : V E) (t : E) :
    M.L x y (M.vector x y t)=0 := by
  rw [vector,L_vel,cross_scaled,←scaled_cross,←sum_cross,cross_self]

variable [CharZero E]

lemma vector_null (M : MassFrame E) (x y : V E) {t : E}
    (eq : M.a+2*M.b*t+M.d*t^2=0) :
    M.metric.B (M.vector x y t) (M.vector x y t)=0 := by
  apply mul_left_cancel₀ (two_ne_zero (α:=E))
  rw [vector,M.pairing_vel,M.xvel,M.yvel]
  let z := x+t • y
  change (M.a • z+M.b • (t • z)) ⋆₃ z + (M.b • z+M.d • (t • z)) ⋆₃ (t • z)=2*0
  simp only [add_dot,mul_dot,dot_mul]
  linear_combination (z ⋆₃ z)*eq

lemma vector_pivot (M : MassFrame E) (x y : V E) (t : E) :
    2*M.metric.B (M.vector x y t) (M.vel x 0)=(M.a+M.b*t)*(x ⋆₃ x+t*(x ⋆₃ y)) := by
  rw [vector,M.pairing_vel,M.xvel,M.yvel,smul_zero,smul_zero,add_zero,add_zero]
  simp only [mul_dot,dot_mul,dot_add]
  ring

theorem Represents.null_axis (u : M.Represents x y T L') (nx : x ⋆₃ x≠0)
    (n : det2 x y≠0) {t : E} (eq : M.a+2*M.b*t+M.d*t^2=0)
    (h : M.a+M.b*t≠0) (k : x ⋆₃ x+t*(x ⋆₃ y)≠0) :
    ∃ e r, (u.forms nx n).Null e r := by
  let z := (M.a+M.b*t)*(x ⋆₃ x+t*(x ⋆₃ y))
  have nz : z≠0 := mul_ne_zero h k
  refine ⟨M.vector x y t,z⁻¹ • M.vel x 0,M.vector_null x y eq,?_,?_,?_⟩
  · change 2*M.metric.B _ _=_
    rw [map_smul,smul_eq_mul,mul_left_comm,M.vector_pivot]
    exact inv_mul_cancel₀ nz
  · rw [u.read,M.vector_fixed]
  · rw [map_smul,u.read,L_vel,cross_self,cross_zero,add_zero,smul_zero]

theorem Represents.factorial (u : M.Represents x y T L') (nx : x ⋆₃ x≠0)
    (n : det2 x y≠0) {t : E} (eq : M.a+2*M.b*t+M.d*t^2=0)
    (h : M.a+M.b*t≠0) (k : x ⋆₃ x+t*(x ⋆₃ y)≠0) (g c : E) :
    UniqueFactorizationMonoid (hypersurface (surface T (L' ⋆₃ L') g c)) := by
  obtain ⟨e,r,v⟩ := u.null_axis nx n eq h k
  exact v.factorial g c
#print axioms Represents.factorial
end
end Three.MassFrame
