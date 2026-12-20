import DilationGeneric

/-! A constant matrix change at the generic point amounts to a derivation of the ordinary real position ideal. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial
variable {a b c d : ℝ}


set_option maxHeartbeats 1200000 in
lemma restriction (w : Ruler.At m h ℓ S φ) (l : Delta (φ.comp sc) D)
    (k : D ∘ (φ ∘ position)=mix (φ ∘ position) (φ (sc a)) (φ (sc b)) (φ (sc c)) (φ (sc d))) :
    Restriction.Holds (positionEquations S) a b c d := by
  let X₀ : V R := (C a : R) • Xd+(C b : R) • Yd
  let Y₀ : V R := (C c : R) • Xd+(C d : R) • Yd
  let T := derivVec (pack X₀ Y₀)
  let ψ := φ.comp embedQ
  have z (j : Idx) : D (ψ (X j))=ψ (T (X j)) := by
    rw [show T (X j)=pack X₀ Y₀ j from derivVec_X _ _]
    rcases j with i|i
    · change D (ψ (X (.inl i)))=ψ ((C a:R)*Xd i+(C b:R)*Yd i)
      rw [map_add,map_mul,map_mul]
      exact congrFun k (.inl i)
    change D (ψ (X (.inr i)))=ψ ((C c:R)*Xd i+(C d:R)*Yd i)
    rw [map_add,map_mul,map_mul]
    exact congrFun k (.inr i)
  have t : Law T := deriv_law _
  have u (p : R) : D (ψ p)=ψ (T p) := by
    induction p using MvPolynomial.induction_on with
    | C x =>
      rw [show T (C x)=0 from derivVec_C _ _,map_zero]
      exact l.fixed x
    | add p q e f => rw [map_add,l.law.add,t.add,map_add,e,f]
    | mul_X p i e => rw [map_mul,prodD l.law,e,z,prodD t,map_add,map_mul,map_mul]
  refine ⟨T,t,derivVec_C _,?_,fun i => derivVec_X _ _,fun i => derivVec_X _ _⟩
  rw [Tilt.proj_eq w.valid,←w.kernel]
  intro p j
  change ψ (T p)=0
  rw [←u,show ψ p=0 from j,l.law.zero]

lemma recover_scale [CharZero E] (w : Ruler.At m h ℓ S φ)
    (e : Restriction.Holds (positionEquations S) 1 0 0 1) :
    Moves (φ.comp sc) (φ ∘ position) (φ ∘ position) := by
  obtain ⟨D,y,t,x,z⟩ := Shear.step w e
  simp only [map_zero,map_one,one_mul,zero_mul,add_zero,zero_add] at x z
  refine ⟨D,⟨y,t⟩,?_⟩
  funext i
  rcases i with i|i
  · exact x i
  exact z i

end
end Three.Dilation
