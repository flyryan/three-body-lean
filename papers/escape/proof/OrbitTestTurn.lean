import OrbitTestFinite

/-! A polynomial vector field rotating both position vectors inside their instantaneous plane. -/
namespace Three.OrbitTest
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.FullNormal _root_.Three.AxesPlane RealPhase.Fibre RealPhase.Data.Frame MvPolynomial
variable {E : Type} [Field E] {m : Data} {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ}
  {φ : Phase →+* E} {ψ : R →+* E} {p f : R} {D : R → R}


def direction : Idx → R := pack ((Xd ×₃ Yd) ×₃ Xd) ((Xd ×₃ Yd) ×₃ Yd)

def turn := derivVec direction

lemma at_direction (ψ : R →+* E) :
    ψ ∘ direction=rotor (Circle.pole (ψ ∘ MvPolynomial.X)) (ψ ∘ MvPolynomial.X) := by
  funext i
  rcases i with i|i
  · change (ψ ∘ ((Xd ×₃ Yd) ×₃ Xd)) i=_
    rw [map_cross,map_cross]
    rfl
  change (ψ ∘ ((Xd ×₃ Yd) ×₃ Yd)) i=_
  rw [map_cross,map_cross]
  rfl

lemma value (ψ : R →+* E) (p : R) :
    ψ (turn p)=FullNormal.test ψ
      (rotor (Circle.pole (ψ ∘ MvPolynomial.X)) (ψ ∘ MvPolynomial.X)) p := by
  rw [turn,derivVec,map_sum,FullNormal.test,←at_direction]
  exact Finset.sum_congr rfl fun i _ => map_mul ψ _ _

lemma at_position (φ : Phase →+* E) (p : R) :
    (φ.comp embedQ) (turn p)=FullNormal.test (φ.comp embedQ)
      (rotor (Circle.pole (φ ∘ position)) (φ ∘ position)) p := by
  have i : (φ.comp embedQ) ∘ MvPolynomial.X=φ ∘ position := by
    funext i
    rcases i with i|i <;> rfl
  rw [value,i]

lemma normalize [LinearOrder E] [IsStrictOrderedRing E] (r : Roots E)
    {Q : Idx → E} (u : Circle.pole Q≠0) :
    ∃ o, UnitAxis Q o ∧ ∃ a : E, rotor o Q=a • rotor (Circle.pole Q) Q := by
  have t := Umbilic.pos u
  obtain ⟨l,e⟩ := r _ t
  have i := left_ne_zero_of_mul (e.trans_ne t.ne')
  refine ⟨l⁻¹ • Circle.pole Q,⟨?_,?_,?_⟩,l⁻¹,?_⟩
  · rw [mul_dot,dot_mul,←e]
    field_simp
  · constructor
    · rw [mul_dot,(Circle.in_plane Q).1,mul_zero]
    rw [mul_dot,(Circle.in_plane Q).2,mul_zero]
  · rw [dot_mul]
    exact mul_ne_zero (inv_ne_zero i) t.ne'
  funext j
  rcases j with j|j
  · exact congrFun (scaled_cross _ _ (Ruler.x Q)) j
  exact congrFun (scaled_cross _ _ (Ruler.y Q)) j

end
end Three.OrbitTest
