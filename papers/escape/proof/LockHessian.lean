import LockOffset

namespace Three.Locked
noncomputable section
open Filter Topology RealPhase ExitWave ExitPlane ExitLine ImpulseGeometry ImpulseSieve
  ExitColumn ExitKernel ExitAngle OpenImpulse
variable {v b q q' Y : Point} {m : Data} {g δ s t : ℝ} {x y z : V ℝ}

/-! Transpose the displacement derivative of one impulse at a time.
Radial edges introduce no divisions by a height. -/

def response (m : Data) (v : Point) (g : ℝ) (q : Point) :=
  SampleWindow.difference v (OpenRegular.field m v g (q,U m v g q))

def form (r c d q₁ q₂ v₁ v₂ j : ℝ) :=
  (-(r⁻¹^2)*(q₁/d/r))*v₂ +
    ((r*(r+c))⁻¹*(j-v₁/d*v₂) +
    (-((r*(r+c))⁻¹ ^ 2) * ((2*r+c)*(q₁/d/r)+r*(v₁/d))) * (q₂-c*v₂))

lemma form_sym {r c d : ℝ} (p : r≠0) (a : r+c≠0) (b : d≠0)
    (q₁ q₂ v₁ v₂ j : ℝ) :
    form r c d q₁ q₂ v₁ v₂ j=form r c d q₂ q₁ v₂ v₁ j := by
  unfold form
  field_simp
  ring

lemma apply_form (v q Y b : Point) (i : Edge) :
    OpenImpulse.diff v q i Y ⋆₃ edgeAt b i =
      form (size v q i) (center v q i) (speed v i)
       (edgeAt q i ⋆₃ edgeAt Y i) (edgeAt q i ⋆₃ edgeAt b i)
       (edgeAt v i ⋆₃ edgeAt Y i) (edgeAt v i ⋆₃ edgeAt b i) (edgeAt Y i ⋆₃ edgeAt b i) := by
  simp only [OpenImpulse.diff,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    rateB,rateR_apply,smul_eq_mul,impact_apply,add_dot,sub_dot,mul_dot]
  rfl

lemma symmetric (p : Apart v) (e : Ahead v q) (Y b : Point) (i : Edge) :
    OpenImpulse.diff v q i Y ⋆₃ edgeAt b i =
    OpenImpulse.diff v q i b ⋆₃ edgeAt Y i := by
  rw [apply_form,apply_form,dot_comm (edgeAt Y i) (edgeAt b i)]
  exact form_sym (e.pos p i).ne' (add_pos (e.pos p i) (e i)).ne' (speed_ne p i) _ _ _ _ _

def massForm (a b W Z : ℝ) (x y z : V ℝ) :=
  -a*b*(a+b)/2 * W^2 * (x ⋆₃ x+y ⋆₃ y)
  + a^2*b*W^2*(x ⋆₃ y)
  - a^2*b*W*Z*((x+y) ⋆₃ z)
  - a^3*Z^2*(z ⋆₃ z)

def energy (m : Data) (v : Point) (g : ℝ) (q : Point) :=
  massForm m.m₁ m.m₂ (ExitColumn.wt v g .x) (ExitColumn.wt v g .z)
    (piece v q .x) (piece v q .y) (piece v q .z)

def flux (m : Data) (v : Point) (g : ℝ) (q Y : Point) :=
  -m.m₁*m.m₂*ExitColumn.wt v g .x *
    (OpenImpulse.diff v q .x Y ⋆₃ edgeAt (U m v g q) .x +
     OpenImpulse.diff v q .y Y ⋆₃ edgeAt (U m v g q) .y)
  - m.m₁^2*ExitColumn.wt v g .z * (OpenImpulse.diff v q .z Y ⋆₃ edgeAt (U m v g q) .z)

namespace Axes
variable (R : Axes v)

include R in
lemma weight (g : ℝ) : ExitColumn.wt v g .y=ExitColumn.wt v g .x := by rw [ExitColumn.wt,ExitColumn.wt,R.tied]

lemma transpose (eq : m.m₁=m.m₃) (e : Ahead v q) (g : ℝ) :
    response m v g q = flux m v g q (R.test m) := by
  have p:=R.window.apart
  have a:=m.h₁
  have b:=m.h₂
  unfold flux
  rw [symmetric p e,symmetric p e (R.test m) _ .y,symmetric p e (R.test m) _ .z,
    R.testX,R.testY,R.testZ,at_z v]
  unfold response SampleWindow.difference cov OpenRegular.field DU tri
  have negEdge (x : Point) (i : Edge) : edgeAt (-x) i= -edgeAt x i :=
    map_neg (component i) x
  simp only [LinearMap.add_apply,LinearMap.comp_apply,negEdge,PathForce.edge_add,
    ExitColumn.edge,coupling,Data.leftMass,Data.rightMass,←eq,R.weight,dot_add,
    dot_sub,dot_mul]
  simp only [show ∀ x y:V ℝ,x ⋆₃ (-y)= -(x ⋆₃ y) by intros; simp [dot3];ring,
    dot_add,dot_mul,dot_comm _ (edgeAt v .x),dot_comm _ (edgeAt v .y)]
  field_simp
  ring

end Axes

end
end Three.Locked
