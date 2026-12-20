import NullAxis

/-! A two-column inverse mass matrix. Momentum rather than an
orthonormal frame makes the horizontal null pair explicit. -/
namespace Three
noncomputable section
open MvPolynomial RealPhase.Data
variable {E : Type} [Field E]

structure MassFrame (E : Type) [Field E] where
  a : E
  b : E
  d : E
  nondeg : a*d-b*b≠0

namespace MassFrame
variable (M : MassFrame E)

def det := M.a*M.d-M.b*M.b
lemma det_ne : M.det≠0 := M.nondeg

def vel (p q : V E) : Vel E := pack (M.a • p+M.b • q) (M.b • p+M.d • q)
def fst (w : Vel E) := M.det⁻¹ • (M.d • xx w + (-M.b) • yy w)
def snd (w : Vel E) := M.det⁻¹ • ((-M.b) • xx w + M.a • yy w)
lemma xvel (p q) : xx (M.vel p q)=M.a • p+M.b • q := rfl
lemma yvel (p q) : yy (M.vel p q)=M.b • p+M.d • q := rfl

lemma fst_vel (p q) : M.fst (M.vel p q)=p := by
  rw [fst,M.xvel,M.yvel]
  apply (inv_smul_eq_iff₀ M.det_ne).mpr
  funext i
  simp only [det,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma snd_vel (p q) : M.snd (M.vel p q)=q := by
  rw [snd,M.xvel,M.yvel]
  apply (inv_smul_eq_iff₀ M.det_ne).mpr
  funext i
  simp only [det,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def L (x y : V E) (w : Vel E) := x ×₃ M.fst w + y ×₃ M.snd w
lemma L_vel (x y p q) : M.L x y (M.vel p q)=x ×₃ p+y ×₃ q := by
  rw [L,fst_vel,snd_vel]

lemma onto {x y : V E} (nx : x ⋆₃ x≠0) (n : det2 x y≠0) (r : V E) :
    ∃ w, M.L x y w=r := by
  let z := x ×₃ y
  have nz : z ⋆₃ z≠0 := by unfold z;rw [cross_sq];exact n
  let q := ((x ⋆₃ r)/(z ⋆₃ z)) • z
  let v := r-y ×₃ q
  have t : x ⋆₃ v=0 := by
    unfold v
    rw [dot_sub,dot_cycle]
    change x ⋆₃ r-z ⋆₃ (((x ⋆₃ r)/(z ⋆₃ z)) • z)=0
    rw [dot_mul,div_mul_cancel₀ _ nz,sub_self]
  let p := (x ⋆₃ x)⁻¹ • (v ×₃ x)
  have s : x ×₃ p=v := by
    unfold p
    rw [cross_scaled,double_cross,t,
      zero_smul,sub_zero,inv_smul_smul₀ nx]
  exact ⟨M.vel p q,by rw [L_vel,s];exact sub_add_cancel _ _⟩

variable [CharZero E]

def metric : MetricSix E :=
  weighted (s:=(2:E)⁻¹) (d:=M.det⁻¹) (a:=M.d) (b:= -M.b) (f:=M.a)
    (by norm_num) (inv_ne_zero M.det_ne)
    (by rw [neg_mul_neg,mul_comm M.d];exact M.nondeg)

lemma pairing_vel (p q : V E) (w : Vel E) :
    2*M.metric.B (M.vel p q) w=xx w ⋆₃ p+yy w ⋆₃ q := by
  change 2*((2:E)⁻¹*(xx w ⋆₃ M.fst (M.vel p q)+yy w ⋆₃ M.snd (M.vel p q)))=_
  rw [fst_vel,snd_vel,mul_inv_cancel_left₀ two_ne_zero]

variable {T : Poly E} {L' : V (Poly E)} {x y : V E}

structure Represents (x y : V E) (T : Poly E) (L' : V (Poly E)) : Prop where
  kinetic : Hom 2 T
  angular : WeightV 1 L'
  form (w : Vel E) : eval w T=M.metric.B w w
  turns (w : Vel E) : eval w ∘ L'=M.L x y w

variable {M}
def Represents.forms (u : M.Represents x y T L') (nx : x ⋆₃ x≠0) (n : det2 x y≠0) :
    SpatialForms T L' where
  M := M.metric
  kinetic := u.kinetic
  angular := u.angular
  metric := u.form
  onto r := by
    obtain ⟨w,t⟩ := M.onto nx n r
    exact ⟨w,(u.turns w).trans t⟩

lemma Represents.read (u : M.Represents x y T L') (nx : x ⋆₃ x≠0) (n : det2 x y≠0)
    (w : Vel E) : (u.forms nx n).measure w=M.L x y w :=
  ((u.forms nx n).observe w).trans (u.turns w)

end MassFrame
end
end Three
