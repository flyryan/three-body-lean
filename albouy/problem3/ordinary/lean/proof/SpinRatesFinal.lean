import SpinRatesMember

/-! The whole real family on a nonzero angular momentum level, with no assumptions on a target such as being a triangle. -/
namespace Three.SpinRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.Oval _root_.Three.Place MvPolynomial _root_.Three.SpinAxis _root_.Three.AxisRoom _root_.Three.SpinTurn _root_.Three.Stretch
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D Z : E → E} {x y w z o : V E} {Q U a b : Idx → E}
  {R T W : V ℝ} {q v : Point}


def states (m : Data) (h : ℝ) (ℓ : V ℝ) (t : Edge) (i : Bool) (e : V ℝ) : Set Snapshot :=
  {r∈m.shell h ℓ | Sector t i ℓ r ∧ (i=false → bearing t r.1.pair=e)}

theorem equality (w : Ruler.At m h ℓ S φ) (n : ∃ r∈S, area r≠0)
    (p : Pattern m t i ℓ S) (b : ℓ≠0) (c : m.algebraicOnEnergy h S)
    (flow : Dilation.Motion m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)
      (φ ∘ (m.derivative ∘ velocity)) D Z) (seed : r∈S) :
    S=states m h ℓ t i (bearing t r.1.pair) := by
  ext s
  constructor
  · intro a
    refine ⟨w.level a,(p.2 s a).2,?_⟩
    rintro rfl
    exact directed w p b a seed
  rintro ⟨u,z,v⟩
  exact member w n p b c flow u ⟨z.1,fun e => ⟨r,seed,v e⟩⟩ z.2

theorem classify (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (n : ∃ r∈S, area r≠0) (b : ℓ≠0)
    (k : (cartEquations S).height=(positionEquations S).height+5) :
    ∃ t i, twin m t=Jacobi.opposite m (Axial.right t) ∧
      ∀ r∈S, S=states m h ℓ t i (bearing t r.1.pair) := by
  obtain ⟨t,i,a⟩ := AxisRoom.patterns s p u n k
  obtain ⟨U,j,y⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h ℓ S (germAt U) := ⟨s,j⟩
  have z (i) : 0<germAt U (rootVar i) := y _ (Jacobi.pos_root w.valid i)
  obtain ⟨F,Z,e⟩ := Dilation.actual w u n ((VelocityGap.detect s p u n).mp k).2 z
  exact ⟨t,i,a.1.mass,fun _ seed => equality w n a b c e seed⟩

end
end Three.SpinRates
