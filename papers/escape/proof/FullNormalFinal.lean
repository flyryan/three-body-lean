import FrameLawFinal
import FullNormalPlane

/-! Symmetric pairing and existence at the physical generic point. -/
namespace Three.FullNormal
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y R H C P N V₁ : Idx → E}
  {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {φ : Phase →+* E}


section
variable (n : Normal m g Q N)
include n

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Normal.exchange (d : Delta g D) (i : Delta g J) :
    Oval.weight m g (D ∘ N) (J ∘ Q)=Oval.weight m g (J ∘ N) (D ∘ Q) := by
  have p := congrArg D (n.orthogonal (W:=J ∘ Q) ⟨_,i,rfl⟩)
  have q := congrArg J (n.orthogonal (W:=D ∘ Q) ⟨_,d,rfl⟩)
  have k := n.orthogonal (show Moves g Q (bracket D J ∘ Q) from ⟨_,d.br i,rfl⟩)
  rw [vec,right_sub] at k
  rw [metric_rate m d,d.law.zero] at p
  rw [metric_rate m i,i.law.zero] at q
  linear_combination p-q-k

lemma Normal.basic : FrameLaw.Basic g Q N := by
  intro D d e
  apply n.detect
  · have h := congrArg D n.norm
    rw [metric_rate m d,metric_rate m d,e,right_zero,right_zero,Oval.sym m g 0 Q,right_zero] at h
    simpa using h
  rintro _ ⟨J,i,rfl⟩
  rw [n.exchange d i,e,right_zero]

lemma Normal.station (d : Delta g D) (z : Delta g J) (a : J ∘ Q=0) :
    bracket J D ∘ N=J ∘ (D ∘ N) ∧ bracket J D ∘ Q=J ∘ (D ∘ Q) := by
  rw [vec,vec,n.basic J z a,a,zeroV d.law,sub_zero,sub_zero]
  exact ⟨rfl,rfl⟩

end
open RealPhase.Fibre RealPhase.Data.Frame

theorem physical (w : Ruler.At m h ℓ S φ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (j : ∃ r∈S, area r≠0) (b : ¬m.isosceles S)
    (t : (cartEquations S).height=(positionEquations S).height+5)
    (u : ∀ i, 0<φ (rootVar i)) :
    ∃ F Z N, Motion m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)
      (φ ∘ (m.derivative ∘ velocity)) F Z ∧ Normal m (φ.comp sc) (φ ∘ position) N := by
  obtain ⟨_,_,a,l,_,d,_⟩ := PlaneRank.classify w.level p v j b t
  obtain ⟨i,z⟩ := a.1
  obtain ⟨F,Z,y⟩ := actual w v j (fun e => z (e i)) u
  have r : ¬Moves (φ.comp sc) (φ ∘ position) (φ ∘ position) := by
    intro q
    have o : positionEquations S≠⊥ := by
      intro e
      rw [e,Ideal.height_bot] at d
      exact zero_ne_one d
    have k : narrow m (φ.comp sc) (φ ∘ position) :=
      fun f => l (Dilation.normal (Dilation.total w f) o)
    exact b (lift_symmetry w v (y.symmetric k q (read_newton w j u) (matrix_force m _)))
  obtain ⟨N,n⟩ := construct w p d r
  exact ⟨F,Z,N,y,n⟩

end
end Three.FullNormal
