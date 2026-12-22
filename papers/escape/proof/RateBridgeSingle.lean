import RateBridgeRead

/-! At relative height five, one independent rate controls all the others. -/
namespace Three.RateBridge
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre ZPlane
variable {E : Type} [Field E] [CharZero E] {φ : Phase →+* E} {Z F : E → E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {i j : Idx}


open MvPolynomial Freedom

theorem controls (w : Ruler.At m h ℓ S φ) (p : (cartEquations S).IsPrime)
    (t : (positionEquations S).height+5 ≤ (cartEquations S).height)
    (u : ¬rateEquation S i) (z : Law Z) (g : Fibre.Fixes φ Z) (b : Z (φ (velocity i))=0) :
    ∀ j, Z (φ (velocity j))=0 := by
  intro j
  rw [←Freedom.counted,←Freedom.positions] at t
  obtain ⟨f,d,a,c⟩ := sample_coeff (Freedom.valid p) t (i:=i)
    (fun e => u ((Freedom.physical _).mp e)) j
  apply fixed _ z (first i z g b) (f:=f)
  · have e := (vanishes w _).mpr a
    change (φ.comp cart) (Polynomial.eval₂ (scalar i) (X j) f)=0 at e
    rwa [Polynomial.hom_eval₂,show (φ.comp cart) (X j)=φ (velocity j) from
      congrArg φ (input j)] at e
  intro n
  apply c
  apply (vanishes w _).mp
  change ((φ.comp cart).comp (scalar i)) (f.coeff d)=0
  rw [←Polynomial.coeff_map,n,Polynomial.coeff_zero]

theorem middle (w : Ruler.At m h ℓ S φ) (p : (cartEquations S).IsPrime)
    (t : (cartEquations S).height=(positionEquations S).height+5) :
    (∃ Z, Law Z ∧ Fibre.Fixes φ Z ∧ ¬∀ i, Z (φ (velocity i))=0) ∧
      ∃ i, ∀ Z, Law Z → Fibre.Fixes φ Z → Z (φ (velocity i))=0 →
        ∀ j, Z (φ (velocity j))=0 := by
  obtain ⟨i,u⟩ := (middle_case w.level p t).1
  exact ⟨Jacobi.vertical w.valid w.kernel (fun q => u (q i)),
    i,fun _ z => controls w p t.ge u z⟩

end
end Three.RateBridge
