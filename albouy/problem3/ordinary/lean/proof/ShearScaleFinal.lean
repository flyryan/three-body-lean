import ShearScaleRecover

/-! The physical shear uses at most one square root and preserves the product obstruction. -/
namespace Three.ShearScale
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice _root_.Three.ForceValue _root_.Three.ShearPrime
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D : E → E} {a b h k t μ l u v j : E} {Q R N W A X₀ U : Idx → E}
  {o x y : V E} {r f : Edge → E} {K H₀ : Subfield E}


open SquareClasses

structure Extension (K : Subfield E) (d : Law D) (R Q : Idx → E) (t a μ k : E) : Prop where
  base : ShearPrime.field d≤K
  ell : t∈K
  pos : InField K Q
  coeff : μ∈K
  curv : k∈K
  revert : t∈ShearPrime.field d → K=ShearPrime.field d
  flat : a=0 → t∈ShearPrime.field d
  product : ¬Sq K.toSubring ((Ruler.x R ⋆₃ Ruler.x R)*
    ((Ruler.x R+Ruler.y R) ⋆₃ (Ruler.x R+Ruler.y R)))

variable (s₀ : SphereSlice.Locus m g Q N k o W a μ h)
    (u₀ : Shift g Q W R t a h D)
include s₀ u₀

theorem extension : ∃ K, Extension K u₀.delta.law R Q t a μ k := by
  obtain ⟨_,_,K,b,i,j,w⟩ := ShearPrime.separate u₀.along (live s₀ u₀) (discriminant s₀ u₀)
  obtain ⟨z,q,c,e⟩ := parameters s₀ u₀ b i
  refine ⟨K,b,z,q,c,e,?_,?_,w⟩
  · intro t₀
    apply j
    exact (ShearPrime.field u₀.delta.law).add_mem
      ((ShearPrime.field u₀.delta.law).mul_mem (u₀.quadratic m).mem t₀) (u₀.offset m).mem
  intro a₀
  exact affine s₀ u₀ (by rw [a₀,zero_mul])

omit u₀ in
theorem physical (w : Rigidity.Newton m g Q r f) :
    ∃ D R K, ∃ s : Shift g Q W R (r .y) a h D, Extension K s.delta.law R Q (r .y) a μ k := by
  obtain ⟨D,R,s⟩ := choose s₀ w
  obtain ⟨K,z⟩ := extension s₀ s
  exact ⟨D,R,K,s,z⟩

end
end Three.ShearScale
