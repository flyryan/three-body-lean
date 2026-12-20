import LineForcesFinal

/-! Velocities algebraic over positions are fixed under every variation fixing positions -/
namespace Three.LineAxis
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic LineOrder Jacobi
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E} {σ : Edge → ℝ} {F Z : E → E} {m : Data} {h : ℝ} {S : Set Snapshot}


lemma pinned [CharZero E] (w : Ruler.At m h 0 S φ) (q : algebraicRates S)
    (d : Law Z) (b : Fibre.Fixes φ Z) (i : Idx) : Z (φ (velocity i)) = 0 := by
  obtain ⟨p,⟨j,t⟩,v⟩ := q i
  apply RateBridge.fixed (φ.comp embedQ) d (fun a => b _) (f := p)
  · rw [←Polynomial.hom_eval₂,w.vanishes]
    rintro _ ⟨r,k,rfl⟩
    have l : (observe (relative r)).comp embedQ=MvPolynomial.eval r.1.pair :=
      RingHom.ext (applyQ (w.valid r k))
    have z : observe (relative r) (velocity i)=r.2.pair i :=
      congrFun (Axial.read_v (w.valid r k)) i
    rw [Polynomial.hom_eval₂,l,z]
    exact v r k
  intro l
  apply t
  rw [Tilt.proj_eq w.valid]
  change embedQ (p.coeff j) ∈ equationsOf S
  rw [←w.vanishes]
  change (φ.comp embedQ) (p.coeff j) = 0
  rw [←Polynomial.coeff_map,l,Polynomial.coeff_zero]

end
end Three.LineAxis
