import IsoSamplePair

/-! Algebraic Cartesian velocities forbid any variation of the two axis rates at fixed positions. -/
namespace Three.IsoSample
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Axial
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


variable [CharZero E]

theorem pin (l : Law W) (b : ∀ r,W (scalar φ r)=0)
    (x : W ∘ pos φ t false=0) (y : W ∘ pos φ t true=0) :
    Fibre.Fixes φ W := by
  have f : W ∘ (φ ∘ position)=0 := by
    apply Axial.determines t
    intro j
    rw [←Axial.diff l]
    cases j
    · exact x
    exact y
  exact (Fibre.fixes_iff l).mpr ⟨b,fun i=>congrFun f i⟩

theorem pinned (w : Ruler.At m h 0 S φ) (al : algebraicRates S)
    (l : Law W) (b : ∀ r,W (scalar φ r)=0)
    (x : W ∘ pos φ t false=0) (y : W ∘ pos φ t true=0) :
    W ∘ rate φ t false=0 ∧ W ∘ rate φ t true=0 := by
  have f : W ∘ (φ ∘ velocity)=0:=funext (LineAxis.pinned w al l (pin l b x y))
  have e (j) : W ∘ rate φ t j=0 := by rw [rate,Axial.diff l,f,Axial.zero_axis]
  exact ⟨e _,e _⟩

end
end Three.IsoSample
