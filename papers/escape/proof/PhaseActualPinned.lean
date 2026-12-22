import PhaseGravityFinal

/-! Algebraic dependence pins both velocity vectors at a fixed configuration at any angular momentum. -/
namespace Three.PhaseActual
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Axial IsoSample 
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}

open Umbilic LineOrder Jacobi

lemma rate_pinned [CharZero E] (w : Ruler.At m h ℓ S φ) (q : algebraicRates S)
    (d : Law W) (b : Fibre.Fixes φ W) (i : Idx) : W (φ (velocity i)) = 0 := by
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

theorem pinned [CharZero E] (w : Ruler.At m h ℓ S φ) (al : algebraicRates S)
    (l : Law W) (b : ∀ r,W (scalar φ r)=0)
    (x : W ∘ pos φ t false=0) (y : W ∘ pos φ t true=0) :
    W ∘ rate φ t false=0 ∧ W ∘ rate φ t true=0 := by
  have f : W ∘ (φ ∘ velocity)=0:=funext (rate_pinned w al l (pin l b x y))
  have e (j) : W ∘ rate φ t j=0 := by rw [IsoSample.rate,Axial.diff l,f,Axial.zero_axis]
  exact ⟨e _,e _⟩

end
end Three.PhaseActual
