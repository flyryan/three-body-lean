import LockReflect

namespace Three.Locked
noncomputable section
open Filter Topology RealPhase ExitWave ExitPlane ExitLine ImpulseGeometry ImpulseSieve
  ExitColumn ExitKernel ExitAngle OpenImpulse
variable {v b q q' Y : Point} {m : Data} {g δ s t : ℝ} {x y z : V ℝ}

/-! Average the two reflections. Their normal components cancel
on every perturbation. The averaged derivative keeps both scalar tests. -/

def beam (e : V ℝ) (L : ℝ) : V ℝ →ₗ[ℝ] V ℝ where
  toFun x := (2*(e ⋆₃ x)/L) • e - x
  map_add' x y := by
    ext i
    simp only [dot_add,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_smul' a x := by
    ext i
    simp only [dot_mul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

lemma beam_dot {e : V ℝ} {L : ℝ} (h : e ⋆₃ e=L) (n : L≠0) (x y : V ℝ) :
    beam e L x ⋆₃ beam e L y=x ⋆₃ y := by
  simp only [beam,LinearMap.coe_mk,AddHom.coe_mk,sub_dot,dot_sub,dot_mul,mul_dot,h,dot_comm x e]
  field_simp
  ring

namespace Axes
variable (R : Axes v)

lemma low (p q : ℝ) : beam R.A R.L (R.xy p q)=R.xy p (-q) := by
  have l:=R.pos
  ext i
  simp only [beam,LinearMap.coe_mk,AddHom.coe_mk,xy,dot_add,dot_mul,R.long,R.perp,
    Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma upper (p q : ℝ) : (-beam R.H R.L) (R.xy p q)=R.xy p (-q) := by
  have l:=R.pos
  ext i
  simp only [beam,LinearMap.neg_apply,LinearMap.coe_mk,AddHom.coe_mk,xy,dot_add,dot_mul,
    R.high,R.flip,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  field_simp
  ring

def mirror : Reflect v where
  ρ := beam R.A R.L
  dot := beam_dot R.long R.pos.ne'
  one := by rw [R.second,R.low,neg_neg,R.first]
  two := by rw [R.first,R.low,R.second]

def glass : Reflect v where
  ρ := -beam R.H R.L
  dot x y := by
    rw [LinearMap.neg_apply,LinearMap.neg_apply]
    convert beam_dot R.high R.pos.ne' x y using 1
    simp [dot3]
  one := by rw [R.second,R.upper,neg_neg,R.first]
  two := by rw [R.first,R.upper,R.second]

lemma mirror_fixed (z k : ℝ) : R.mirror.turn (R.base z k)=R.base z k := by
  apply edge_ext <;>
    simp only [Reflect.fst,Reflect.snd,R.baseX,R.baseY,mirror,R.low,neg_neg]

lemma glass_fixed (z k : ℝ) : R.glass.turn (R.base z k)=R.base z k := by
  apply edge_ext <;>
    simp only [Reflect.fst,Reflect.snd,R.baseX,R.baseY,glass,R.upper,neg_neg]

lemma composition (x : V ℝ) :
    R.mirror.ρ (R.glass.ρ x)=
      (2*(R.A ⋆₃ x)/R.L) • R.A + (2*(R.H ⋆₃ x)/R.L) • R.H - x := by
  change beam R.A R.L (-(beam R.H R.L x))=_
  rw [map_neg]
  have t : R.A ⋆₃ beam R.H R.L x= -(R.A ⋆₃ x) := by
    simp only [beam,LinearMap.coe_mk,AddHom.coe_mk,dot_sub,dot_mul,R.perp,mul_zero,zero_sub]
  change -((2*(R.A ⋆₃ beam R.H R.L x)/R.L) • R.A - beam R.H R.L x)=_
  rw [t]
  ext i
  simp only [beam,LinearMap.coe_mk,AddHom.coe_mk,Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul]
  ring

lemma projection (b : Point) :
    R.cut (R.along b) (R.across b) =
      (4:ℝ)⁻¹ • (b - R.mirror.turn b - R.glass.turn b + R.mirror.turn (R.glass.turn b)) := by
  have l:=R.pos
  rw [R.identify]
  have subEdge (x y : Point) (i : Edge) : edgeAt (x-y) i= edgeAt x i-edgeAt y i :=
    map_sub (component i) x y
  apply edge_ext <;>
    simp only [subEdge,PathForce.edge_add,PathForce.edge_smul,weld_x,weld_y,Reflect.fst,
      Reflect.snd,R.composition] <;>
    ext i <;>
    simp only [mirror,glass,xy,alpha,beta,LinearMap.neg_apply,beam,LinearMap.coe_mk,
      AddHom.coe_mk,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] <;>
    field_simp <;> ring

lemma skew (eq : m.m₁=m.m₃) {z k : ℝ} (e : Ahead v (R.base z k)) (g : ℝ) (b : Point) :
    responseD m v g (R.base z k) (R.cut (R.along b) (R.across b))=
    responseD m v g (R.base z k) b := by
  have i:=R.mirror.project R eq e (R.mirror_fixed z k) g
  have j:=R.glass.project R eq e (R.glass_fixed z k) g
  rw [R.projection,map_smul,map_add,map_sub,map_sub,i,i,j,smul_eq_mul]
  ring

end Axes

end
end Three.Locked
