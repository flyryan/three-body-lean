import ShearScaleChoose

/-! Degree bounds for the mass pairing along a shear. -/
namespace Three.ShearScale
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice _root_.Three.ForceValue _root_.Three.ShearPrime
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D : E → E} {a b h k t μ l u v j : E} {Q R N W A X₀ U : Idx → E}
  {o x y : V E} {r f : Edge → E} {K H₀ : Subfield E} {i j₀ : ℕ} {d : Law D}


def Bounded (d : Law D) {ι : Type} (v : ι → E) (i : ℕ) := ∀ a, Low d (v a) i

lemma Bounded.constants (d : Law D) {ι : Type} {V : ι → E} (e : D ∘ V=0) :
    Bounded d V 0 := fun a => Low.constant d (congrFun e a)

lemma Bounded.mem {ι : Type} {V : ι → E} (e : Bounded d V i) :
    InField (ShearPrime.field d) V := fun a => (e a).mem

lemma Bounded.dot (u : Bounded d x i) (v : Bounded d y j₀) :
    Low d (x ⋆₃ y) (i+j₀) :=
  (((u _).mul (v _)).add ((u _).mul (v _))).add ((u _).mul (v _))

lemma Bounded.side (u : Bounded d R i) (a : Edge) : Bounded d (Axial.B a R) i := by
  cases a
  · exact fun c => u (.inl c)
  · exact fun c => u (.inr c)
  exact fun c => (u (.inl c)).add (u (.inr c))

lemma Bounded.mass (c : Bounded d g 0) (u : Bounded d Q i) (v : Bounded d R j₀) (m : Data) :
    Low d (Oval.weight m g Q R) (i+j₀) :=
  (((c _).left ((u.side .x).dot (v.side .x))).add
    ((c _).left ((u.side .y).dot (v.side .y)))).add
    ((c _).left ((u.side .z).dot (v.side .z)))

end
end Three.ShearScale
