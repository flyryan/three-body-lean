import ForceSplitProject

/-! Write each Newtonian contribution as a field coefficient times one normalized distance. -/
namespace Three.ForceSplit
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice _root_.Three.ForceValue _root_.Three.ShearPrime _root_.Three.ShearScale SquareClasses
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D : E → E} {a b h k t μ l u v j : E} {Q R N W A X₀ U : Idx → E}
  {o x y : V E} {r f : Edge → E} {K H₀ : Subfield E} {c₁ c₂ u₁ u₂ : E} {i : Edge} {c : ℝ}


def coeff (m : Data) (g : ℝ →+* E) (Q W : Idx → E) (a t : E) (i : Edge) (c : ℝ) :=
  (g c*g m.G*t/(Rigidity.square Q i)^2)*(Axial.B i Q ⋆₃ Axial.B i (W-a • Q))

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma mem (g₀ : InField K g) (q : InField K Q) (w : InField K W) (j : a∈K) (l : t∈K)
    (m : Data) (i : Edge) (c : ℝ) : coeff m g Q W a t i c∈K := by
  have p : InField K (W-a • Q) := fun y => K.sub_mem (w y) (K.mul_mem j (q y))
  have x := q.side i
  exact K.mul_mem (K.div_mem (K.mul_mem (K.mul_mem (g₀ _) (g₀ _)) l)
    (K.pow_mem (x.dot x) 2)) (x.dot (p.side i))

omit [IsStrictOrderedRing E] in
lemma contribution (v : Rigidity.Newton m g Q r f) (n : t≠0) (i : Edge) (c : ℝ) (W) (a : E) :
    g c*f i*(Axial.B i Q ⋆₃ Axial.B i (W-a • Q))=coeff m g Q W a t i c*(r i/t) := by
  have j := (v.positive i).ne'
  rw [coeff,v.length,←v.inverse i]
  field_simp

lemma coefficient_zero (v : Rigidity.Newton m g Q r f) (n : t≠0) (z : c≠0)
    (j : coeff m g Q W a t i c=0) :
    Axial.B i Q ⋆₃ Axial.B i (W-a • Q)=0 :=
  (mul_eq_zero.mp j).resolve_left (div_ne_zero (mul_ne_zero (mul_ne_zero
    ((map_ne_zero_iff g g.injective).mpr z) ((map_ne_zero_iff g g.injective).mpr m.hG.ne')) n)
      (pow_ne_zero _ (v.distinct i)))

end
end Three.ForceSplit
