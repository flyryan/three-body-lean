import ShearScaleDiscriminant

/-! Recover the scale and the normal multiplier in the same field. -/
namespace Three.ShearScale
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice _root_.Three.ForceValue _root_.Three.ShearPrime
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D : E → E} {a b h k t μ l u v j : E} {Q R N W A X₀ U : Idx → E}
  {o x y : V E} {r f : Edge → E} {K H₀ : Subfield E}


variable (s₀ : SphereSlice.Locus m g Q N k o W a μ h)
    (u₀ : Shift g Q W R t a h D)
include s₀ u₀

lemma affine (z : a*Oval.weight m g R R=0) :
    t∈ShearPrime.field u₀.delta.law := by
  have e := law s₀ u₀
  rw [z,zero_mul,zero_add] at e
  have v := live s₀ u₀
  rw [rootValue,z,zero_mul,zero_add] at v
  have u : t=h/(2*Oval.weight m g W R) :=
    (eq_div_iff (mul_ne_zero two_ne_zero v)).mpr (by rw [mul_comm,e])
  apply (congrArg (fun v => v∈ShearPrime.field u₀.delta.law) u).mpr
  exact (ShearPrime.field u₀.delta.law).div_mem u₀.intercept.mem
    ((ShearPrime.field u₀.delta.law).mul_mem
      (Low.constant u₀.delta.law (ZPlane.two u₀.delta.law)).mem (u₀.offset m).mem)

lemma recover (b₀ : ShearPrime.field u₀.delta.law≤K)
    (r₀ : rootValue m g W R t a∈K) : t∈K := by
  by_cases z : a*Oval.weight m g R R=0
  · exact b₀ (affine s₀ u₀ z)
  have j : t=(rootValue m g W R t a-Oval.weight m g W R)/(a*Oval.weight m g R R) := by
    apply (eq_div_iff z).mpr
    rw [rootValue]
    ring
  exact j.symm ▸ K.div_mem (K.sub_mem r₀ (b₀ (u₀.offset m).mem)) (b₀ (u₀.quadratic m).mem)

lemma parameters (b₀ : ShearPrime.field u₀.delta.law≤K)
    (r₀ : rootValue m g W R t a∈K) :
    t∈K ∧ InField K Q ∧ μ∈K ∧ k∈K := by
  have i := recover s₀ u₀ b₀ r₀
  have j : InField K Q := by
    rw [u₀.scale]
    exact fun c => K.mul_mem i (b₀ (u₀.linear.mem c))
  have c : InField K g := fun y => b₀ (u₀.real.mem y)
  have b : μ∈K := by
    have z := (eq_div_iff (mul_ne_zero u₀.live (live s₀ u₀))).mpr (radial s₀ u₀)
    rw [z]
    exact K.div_mem (c.metric j j m) (K.mul_mem i r₀)
  exact ⟨i,j,b,by rw [s₀.coeff.ratio];exact K.mul_mem b (b₀ u₀.param.mem)⟩

end
end Three.ShearScale
