import RotationGapExclude

/-! The spatial family has only the transverse branch. No angular or curvature exception remains. -/
namespace Three.RotationGap
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E} {β α u u₁ : Idx → E} {f g₁ : E}


theorem branch (w : Motion m g Q U A F Z)
    (l₀ : Sphere.spin m g Q U≠0) (j : Slice.Shape m g Q N o t P B I x s)
    (y : Mixed.Curvature m g Q U N k) :
    s≠0 ∧ P≠0 ∧ 0<x ∧ ∃ L M T, FrameLaw.Axes g Q t P B x (1-k) s 1
      ((1-k)*s) ((1-k)*(1+s^2)) L M T := by
  have i := transverse w l₀ j
  have p : P≠0 := fun e => i (SliceRates.radial j w y e).1
  obtain ⟨L,M,T,c,j₀,a⟩ := SliceRates.reduced j y p
  have e := (a.resolve_left (fun h => i h.1)).2
  subst c
  exact ⟨i,p,Slice.positive j p,L,M,T,j₀⟩

open RealPhase.Fibre RealPhase.Data.Frame

variable {h₀ : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {φ : Phase →+* E}

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma nonzero_spin (w : Ruler.At m h₀ ℓ S φ) (l₀ : ℓ≠0) :
    Sphere.spin m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)≠0 := by
  have y : Sphere.spin m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)=
      (φ.comp sc) ∘ (m.mass • ℓ) := w.value
  rw [y]
  intro e
  apply smul_ne_zero m.mass_pos.ne' l₀
  exact funext fun i => (map_eq_zero_iff _ (φ.comp sc).injective).mp (congrFun e i)

theorem physical (w : Ruler.At m h₀ ℓ S φ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (j : ∃ r∈S, area r≠0) (b : ¬m.isosceles S)
    (d : (cartEquations S).height=(positionEquations S).height+5)
    (u₀ : ∀ i, 0<φ (rootVar i)) (a : UnitAxis (φ ∘ position) o) :
    ¬Moves (φ.comp sc) (φ ∘ position) (rotor o (φ ∘ position)) := by
  obtain ⟨F,Z,N,y,n⟩ := FullNormal.physical w p v j b d u₀
  have l₀ := (PlaneRank.classify w.level p v j b d).1
  exact exclude y n (nonzero_spin w l₀) a

end
end Three.RotationGap
