import ForceValueFieldTest

/-! The field test and the plane-section law at the same physical point. -/
namespace Three.ForceValue
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e μ h₁ : E}
  {H₀ : Subfield E} {ψ : RealPhase.Data.Restriction.R →+* E} {p : RealPhase.Data.Restriction.R}


open RealPhase.Fibre RealPhase.Data.Frame
variable {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {φ : Phase →+* E}

lemma equation (w : Ruler.At m h ℓ S φ) (e : (cartEquations S).IsPrime)
    (d : (positionEquations S).height=1) :
    ∃ p, Equation (φ.comp sc) (φ ∘ position) (φ.comp embedQ) p := by
  have := Tilt.pos_prime w.level e
  obtain ⟨p,z⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one d).principal
  change positionEquations S=Ideal.span {p} at z
  exact ⟨p,fun _ => rfl,rfl,fun _ => FullNormal.tangent w z⟩

theorem physical (w : Ruler.At m h ℓ S φ) (e : (cartEquations S).IsPrime)
    (v : m.Persists S) (j : ∃ r∈S, area r≠0) (b : ¬m.isosceles S)
    (d : (cartEquations S).height=(positionEquations S).height+5)
    (u : ∀ i, 0<φ (rootVar i)) (p₁ : UnitAxis (φ ∘ position) o) :
    ∃ N k W a μ h₁ r f, SphereSlice.Locus m (φ.comp sc) (φ ∘ position) N k o W a μ h₁ ∧
      Rigidity.Newton m (φ.comp sc) (φ ∘ position) r f ∧
      Rational m (φ.comp sc) (φ ∘ position) N (Rigidity.pull m (φ.comp sc) f (φ ∘ position)) k := by
  obtain ⟨l,_,_,_,_,h₀,_⟩ := PlaneRank.classify w.level e v j b d
  obtain ⟨F,Z,N,i,n⟩ := FullNormal.physical w e v j b d u
  obtain ⟨p,t⟩ := equation w e h₀
  obtain ⟨k,y⟩ := Mixed.curvature i n
  obtain ⟨W,a,μ,h₁,h₂⟩ := SphereSlice.physical i (RotationGap.nonzero_spin w l) n p₁ y
  obtain ⟨r,f,v₁,v₂⟩ := i.force
  refine ⟨N,k,W,a,μ,h₁,r,f,h₂,v₁,?_⟩
  intro H₀ g₀ q k₀
  rw [←v₂]
  refine force i n y t g₀ q k₀ ?_ ?_
  · have z : Sphere.spin m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)=
        (φ.comp sc) ∘ (m.mass • ℓ) := w.value
    rw [z]
    exact fun i => g₀ ((m.mass • ℓ) i)
  rw [Torque.total_energy w j u]
  exact g₀ _

end
end Three.ForceValue
