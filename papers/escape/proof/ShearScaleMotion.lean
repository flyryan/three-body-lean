import ShearPrimeFinal

/-! Normalize a planar change so that the second side stays fixed. -/
namespace Three.ShearScale
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice _root_.Three.ForceValue _root_.Three.ShearPrime
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D : E → E} {a b h k t μ l u v j : E} {Q R N W A X₀ U : Idx → E}
  {o x y : V E} {r f : Edge → E} {K H₀ : Subfield E}


structure Shift (g : ℝ →+* E) (Q W R : Idx → E) (t a h : E) (D : E → E) : Prop where
  delta : Delta g D
  scale : Q=t • R
  live : t≠0
  along : Along D (Ruler.x R) (Ruler.y R)
  coeff : D a=0
  center : D ∘ W=0
  level : D h=0

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma normalized [CharZero E] (d : Law D) (z : Ruler.y Q ⋆₃ Ruler.y Q=t^2)
    (j : Ruler.x Q ×₃ Ruler.y Q≠0)
    (u : D ∘ Q=pack (Ruler.y Q) 0-b • Q) (e : Q=t • R) (n : t≠0) :
    Along D (Ruler.x R) (Ruler.y R) := by
  have i : D ∘ Ruler.y Q=(-b) • Ruler.y Q := by
    funext c
    have r := congrFun u (.inr c)
    change D (Ruler.y Q c)=0-b*Ruler.y Q c at r
    rw [zero_sub,←neg_mul] at r
    exact r
  have r : D t=(-b)*t := by
    have y := congrArg D z
    rw [dif_sq d,i,dot_mul,z,Umbilic.two d] at y
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α:=E)) n)
    linear_combination -y
  have x₁ : Ruler.x Q=t • Ruler.x R := by rw [e];rfl
  have y₁ : Ruler.y Q=t • Ruler.y R := by rw [e];rfl
  rw [x₁,y₁,scaled_cross,cross_scaled] at j
  rw [y₁,mul_dot,dot_mul] at z
  have v : D ∘ (t • R)=D t • R+t • (D ∘ R) := funext fun _ => prodD d _ _
  rw [y₁,e,v,r] at u
  refine ⟨d,?_,?_,?_,fun v => j (by rw [v,smul_zero,smul_zero])⟩
  · funext c
    have h := congrFun u (.inl c)
    change (-b*t)*Ruler.x R c+t*D (Ruler.x R c)=t*Ruler.y R c-b*(t*Ruler.x R c) at h
    change D (Ruler.x R c)=Ruler.y R c
    apply mul_left_cancel₀ n
    linear_combination h
  · funext c
    have h := congrFun u (.inr c)
    change (-b*t)*Ruler.y R c+t*D (Ruler.y R c)=0-b*(t*Ruler.y R c) at h
    change D (Ruler.y R c)=0
    apply mul_left_cancel₀ n
    linear_combination h
  apply mul_left_cancel₀ (pow_ne_zero 2 n)
  linear_combination z

end
end Three.ShearScale
