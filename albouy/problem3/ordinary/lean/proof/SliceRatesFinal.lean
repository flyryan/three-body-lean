import SliceRatesRadial

/-! The two alternatives at an ordinary generic point on any surviving position hypersurface. -/
namespace Three.SliceRates
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E}


def Alternatives (g : ℝ →+* E) (Q t P B : Idx → E) (k x s : E) :=
  (P=0 ∧ s=0 ∧ k=1 ∧ x=0) ∨
  (P≠0 ∧ ∃ L M T c, FrameLaw.Axes g Q t P B x (1-k) s c ((1-k)*s) ((1-k)*(c+s^2)) L M T ∧
    ((s=0 ∧ c=0) ∨ (s≠0 ∧ c=1)))

theorem alternatives (f : Slice.Shape m g Q N o t P B I x s)
    (v : Motion m g Q U A F Z) (y : Mixed.Curvature m g Q U N k) :
    Alternatives g Q t P B k x s := by
  by_cases p : P=0
  · exact Or.inl ⟨p,radial f v y p⟩
  exact Or.inr ⟨p,SliceRates.reduced f y p⟩

def Classified (m : Data) (g : ℝ →+* E) (Q U A : Idx → E) :=
  ∃ F Z N o t P B I x s k, Motion m g Q U A F Z ∧ Slice.Shape m g Q N o t P B I x s ∧
    Mixed.Curvature m g Q U N k ∧ Alternatives g Q t P B k x s

theorem classified (v : Motion m g Q U A F Z) (n : FullNormal.Normal m g Q N)
    (r : Roots E) : Classified m g Q U A := by
  obtain ⟨k,y⟩ := Mixed.curvature v n
  obtain ⟨o,p⟩ := AxesPlane.choose r v.triangle
  obtain ⟨t,P,B,I,x,s,f⟩ := Slice.choice n p
  exact ⟨F,Z,N,o,t,P,B,I,x,s,k,v,f,y,alternatives f v y⟩

open RealPhase.Fibre RealPhase.Data.Frame

theorem physical {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {φ : Phase →+* E}
    (w : Ruler.At m h ℓ S φ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (j : ∃ r∈S, area r≠0) (b : ¬m.isosceles S)
    (d : (cartEquations S).height=(positionEquations S).height+5)
    (u : ∀ i, 0<φ (rootVar i)) (r : Roots E) :
    Classified m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)
      (φ ∘ (m.derivative ∘ velocity)) := by
  obtain ⟨F,Z,N,y,n⟩ := FullNormal.physical w p v j b d u
  exact classified y n r

end
end Three.SliceRates
