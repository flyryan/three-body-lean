import WideQuad

/-! Over any characteristic-zero extension field a nonsingular kinetic
form on six coordinates retains rank at least four on every hyperplane.
This includes hyperplanes with an isotropic normal. -/
namespace Three
noncomputable section
open MvPolynomial

variable {E : Type} [Field E]

abbrev Vel (E : Type) := Idx → E

structure MetricSix (E : Type) [Field E] where
  B : Vel E → (Vel E →ₗ[E] E)
  symm (v w) : B v w=B w v
  sep (v) : (∀ w, B v w=0) → v=0

theorem MetricSix.wide [CharZero E] (M : MetricSix E)
    (b : Vel E →ₗ[E] E) (r : Vel E) (t : b r=1)
    (p : Poly E) (g : E) (k : ∀ x, b x=0 → eval x p=M.B x x-g) : Wide p := by
  intro u h
  obtain ⟨w,n,d,q,z⟩ := five_linear (fun i => affinePart (u i) (h i)) b (M.B r)
  by_contra bad
  have same (x) : eval (x+w) p=eval x p := by
    by_contra e
    apply bad
    refine ⟨x+w,x,fun i => ?_,e⟩
    have l : eval w (u i)-eval 0 (u i)=0 := z i
    linear_combination (affine_add (h i) x w) + l
  have zero : M.B w w=0 := by
    have y := same 0
    rw [zero_add,k w d,k 0 (map_zero b),map_zero] at y
    exact sub_left_inj.mp y
  have van (x) (j : b x=0) : M.B w x=0 := by
    have e := same x
    rw [k _ (by rw [map_add,d,j,add_zero]),k _ j,map_add,M.symm (x+w) x,
      M.symm (x+w) w,map_add,map_add,M.symm x w,zero] at e
    apply mul_left_cancel₀ (two_ne_zero (α:=E))
    linear_combination e
  apply n
  apply M.sep
  intro x
  have f := van (x-b x • r) (by rw [map_sub,map_smul,t,smul_eq_mul,mul_one,sub_self])
  rwa [map_sub,map_smul,M.symm w r,q,smul_zero,sub_zero] at f

namespace RealPhase.Data
def xx (x : Vel E) : V E := fun i => x (.inl i)
def yy (x : Vel E) : V E := fun i => x (.inr i)

def pairing (s d a b f : E) (x y : Vel E) : E :=
  s*(xx y ⋆₃ (d • (a • xx x+b • yy x))+yy y ⋆₃ (d • (b • xx x+f • yy x)))

lemma pairing_symm (s d a b f : E) (x y : Vel E) :
    pairing s d a b f x y=pairing s d a b f y x := by
  simp only [pairing,dot_mul,dot_add]
  rw [dot_comm (xx x) (xx y),dot_comm (yy x) (yy y),dot_comm (xx x) (yy y),
    dot_comm (yy x) (xx y)]
  ring

def weighted {s d a b f : E} (ns : s≠0) (nd : d≠0) (u : a*f-b*b≠0) :
    MetricSix E where
  B x :=
    { toFun := pairing s d a b f x
      map_add' := by
        intro y z
        rw [pairing,pairing,pairing,
          show xx (y+z)=xx y+xx z from rfl,show yy (y+z)=yy y+yy z from rfl,add_dot,add_dot]
        ring
      map_smul' := by
        intro g y
        change pairing _ _ _ _ _ _ _=g*pairing _ _ _ _ _ _ _
        rw [pairing,pairing,show xx (g • y)=g • xx y from rfl,show yy (g • y)=g • yy y from rfl,
          mul_dot,mul_dot]
        ring }
  symm := pairing_symm _ _ _ _ _
  sep := by
    intro x h
    have h' (y) : pairing s d a b f x y=0 := h y
    have l (i) : a*xx x i+b*yy x i=0 := by
      have e := h' (pack (unit i) 0)
      rw [pairing,show xx (pack (unit i:V E) 0)=unit i from rfl,
        show yy (pack (unit i:V E) 0)=0 from rfl,zero_dot,add_zero,unit_dot,
        Pi.smul_apply,smul_eq_mul] at e
      exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ns)).resolve_left nd
    have r (i) : b*xx x i+f*yy x i=0 := by
      have e := h' (pack 0 (unit i))
      rw [pairing,show xx (pack 0 (unit i:V E))=0 from rfl,
        show yy (pack 0 (unit i:V E))=unit i from rfl,zero_dot,zero_add,unit_dot,
        Pi.smul_apply,smul_eq_mul] at e
      exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ns)).resolve_left nd
    funext i
    apply mul_left_cancel₀ u
    cases i with
    | inl j =>
      change _ * xx x j=_ * 0
      linear_combination f*l j - b*r j
    | inr j =>
      change _ * yy x j=_ * 0
      linear_combination a*r j - b*l j

def kineticSix (m : Data) (k : ℝ →+* E) : MetricSix E :=
  weighted (s:=k (2:ℝ)⁻¹) (d:=k m.det⁻¹) (a:=k (m.m₂⁻¹+m.m₃⁻¹))
    (b:=k m.m₂⁻¹) (f:=k (m.m₁⁻¹+m.m₂⁻¹))
    ((map_ne_zero_iff k k.injective).mpr (by norm_num))
    ((map_ne_zero_iff k k.injective).mpr (inv_pos.mpr m.det_pos).ne')
    (by
      rw [←map_mul,←map_mul,←map_sub,
        show (m.m₂⁻¹+m.m₃⁻¹)*(m.m₁⁻¹+m.m₂⁻¹)-m.m₂⁻¹*m.m₂⁻¹=m.det by rw [det];ring]
      exact (map_ne_zero_iff k k.injective).mpr m.det_pos.ne')

end RealPhase.Data
end
end Three
