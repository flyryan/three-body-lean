import ShearClasses

/-! Pass opposite column shears to two derivations of a generic field. -/
namespace Three.Shear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SquareClasses
variable {E : Type} [Field E] {D F : E → E} {x y : V E} {d : Law D}
  {B : Subring E} {i j k : E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot} {φ : Phase →+* E}


open MvPolynomial

lemma step [CharZero E] (w : Ruler.At m h ℓ S φ) {a b c d : ℝ}
    (j : Restriction.Holds (positionEquations S) a b c d) :
    ∃ D : E → E, Law D ∧ (∀ t, D (φ (sc t))=0) ∧
      (∀ i, D (φ (Xcol i))=φ (sc a)*φ (Xcol i)+φ (sc b)*φ (Ycol i)) ∧
      (∀ i, D (φ (Ycol i))=φ (sc c)*φ (Xcol i)+φ (sc d)*φ (Ycol i)) := by
  rw [Tilt.proj_eq w.valid,←w.kernel] at j
  obtain ⟨T,t,h₀,k,h₁,h₂⟩ := j
  let ψ := φ.comp embedQ
  have r := t.post ψ
  have n : ∀ p, ψ p=0 → (ψ ∘ T) p=0 := fun p v => k p v
  obtain ⟨D,l,u⟩ := (descend r n).total
  have e (p) : D (ψ p)=ψ (T p) := u _ _ ⟨p,rfl,rfl⟩
  refine ⟨D,l,fun x => (e (C x)).trans (by rw [h₀,map_zero]),fun i => ?_,fun i => ?_⟩
  · exact (e (Xd i)).trans (by rw [h₁,map_add,map_mul,map_mul];rfl)
  exact (e (Yd i)).trans (by rw [h₂,map_add,map_mul,map_mul];rfl)

lemma motions [CharZero E] (w : Ruler.At m h ℓ S φ) (a : Restriction.All (positionEquations S)) :
    ∃ D F : E → E, Law D ∧ Law F ∧ (∀ t, D (φ (sc t))=0) ∧ (∀ t, F (φ (sc t))=0) ∧
      D ∘ (φ ∘ Xcol)=φ ∘ Ycol ∧ D ∘ (φ ∘ Ycol)=0 ∧
      F ∘ (φ ∘ Xcol)=0 ∧ F ∘ (φ ∘ Ycol)=φ ∘ Xcol := by
  obtain ⟨D,l,u,x,y⟩ := step w a.xy
  obtain ⟨F,o,t,v,z⟩ := step w a.yx
  simp only [map_zero,map_one,zero_mul,one_mul,zero_add,add_zero] at x y v z
  exact ⟨D,F,l,o,u,t,funext x,funext y,funext v,funext z⟩

end
end Three.Shear
