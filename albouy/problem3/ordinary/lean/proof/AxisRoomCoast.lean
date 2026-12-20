import AxisRoomSpan

/-! In the remaining family, both radii change independently in algebraic identities. -/
namespace Three.AxisRoom
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.SpinAxis
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}


def Pattern (m : Data) (t : Edge) (i : Bool) (ℓ : V ℝ) (S : Set Snapshot) :=
  Match m t S ∧ ∀ r∈S, Fixed t i r ∧ Sector t i ℓ r

lemma patterns (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u₀ : m.Persists S) (n : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height=(positionEquations S).height+5) :
    ∃ t i, Pattern m t i ℓ S := by
  obtain ⟨t,i,a,b⟩ := SpinAxis.classify s p u₀ n k
  exact ⟨t,i,a,fun r j => (b _ j).2⟩

theorem scales (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u₀ : m.Persists S) (n : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height=(positionEquations S).height+5)
    (a : Pattern m t i ℓ S) : Stretch.Scales t S := by
  obtain ⟨U,j,b⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h ℓ S (germAt U) := ⟨s,j⟩
  have z (i) : 0<germAt U (rootVar i) := b _ (Jacobi.pos_root w.valid i)
  obtain ⟨F,Z,e⟩ := Dilation.actual w u₀ n ((VelocityGap.detect s p u₀ n).mp k).2 z
  exact Stretch.scales w (radial w n a.1 (fun r j => (a.2 r j).1) e)

end
end Three.AxisRoom
