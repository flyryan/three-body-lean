import ForceSplitLinear

/-! No nonsymmetric prime family on a joint level can have just one free velocity parameter. -/
namespace Three.ForceSplit
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice _root_.Three.ForceValue _root_.Three.ShearPrime _root_.Three.ShearScale SquareClasses
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D : E → E} {a b h k t μ l u v j : E} {Q R N W A X₀ U : Idx → E}
  {o x y : V E} {r f : Edge → E} {K H₀ : Subfield E} {c₁ c₂ u₁ u₂ : E} {i : Edge} {c : ℝ}


theorem DataSet.impossible (s : DataSet m g Q N W R k o a μ h r f D K) : False := by
  obtain ⟨a₀,x₀,z₀⟩ := s.zero
  have y₀ : Axial.B .y W ⋆₃ Axial.B .y R=0 :=
    remaining s.shear.delta.law s.shear.along.dx s.shear.along.dy s.shear.center x₀ z₀
  apply ShearScale.live s.locus s.shear
  rw [ShearScale.rootValue,a₀,zero_mul,zero_mul,zero_add,Oval.weight,x₀,y₀,z₀]
  ring

theorem obstruction (s₀ : SphereSlice.Locus m g Q N k o W a μ h)
    (z : Rigidity.Newton m g Q r f)
    (v : ForceValue.Rational m g Q N (Rigidity.pull m g f Q) k) : False := by
  obtain ⟨D,R,K,s,j⟩ := ShearScale.physical s₀ z
  exact (show DataSet m g Q N W R k o a μ h r f D K from ⟨s₀,z,v,s,j⟩).impossible

open RealPhase.Fibre RealPhase.Data.Frame
variable {h₀ : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {φ : Phase →+* E}

theorem point (w : Ruler.At m h₀ ℓ S φ) (q : (cartEquations S).IsPrime)
    (v : m.Persists S) (j : ∃ z∈S, area z≠0) (b : ¬m.isosceles S)
    (d : (cartEquations S).height=(positionEquations S).height+5)
    (u : ∀ i, 0<φ (rootVar i)) (l : Roots E) : False := by
  obtain ⟨_,_,_,y,_⟩ := FullNormal.physical w q v j b d u
  obtain ⟨o,i⟩ := AxesPlane.choose l y.triangle
  obtain ⟨_,_,_,_,_,_,_,_,s,n,z⟩ := ForceValue.physical w q v j b d u i
  exact obstruction s n z

theorem symmetry (e : S ⊆ m.shell h₀ ℓ) (q : (cartEquations S).IsPrime)
    (v : m.Persists S) (j : ∃ z∈S, area z≠0)
    (d : (cartEquations S).height=(positionEquations S).height+5) :
    m.isosceles S := by
  by_contra b
  obtain ⟨U,k,y⟩ := Jacobi.generic (W:=relative '' S) ((same_prime e).mp q)
  have w : Ruler.At m h₀ ℓ S (germAt U) := ⟨e,k⟩
  have t (i) : 0<germAt U (rootVar i) := y _ (Jacobi.pos_root w.valid i)
  exact point w q v j b d t (Jacobi.germ_roots U)

end
end Three.ForceSplit
