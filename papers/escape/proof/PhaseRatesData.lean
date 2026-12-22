import PhaseKineticFinal

/-! Separate position requirements from the two free scalar rates. -/
namespace Three.PhaseRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}


def Layout (m : Data) (t : Edge) (j : Bool) (ℓ e : V ℝ) (P : Triple) :=
  P.apart ∧ m.Centered P ∧ Aligned t j ℓ P.pair ∧ (j=false → Place.bearing t P.pair=e)

def rate (m : Data) (t : Edge) (j : Bool) (ℓ x : V ℝ) (a b : ℝ) :=
  m.body (a • Stretch.slide t j ℓ+
    (b • Stretch.slide t (!j) x+Stretch.slide t (!j) (SpinRates.drift x (turn m t j ℓ))))

lemma along (m : Data) (t : Edge) (j : Bool) (ℓ x : V ℝ) (a b : ℝ) :
    axis t j (rate m t j ℓ x a b).pair=a • ℓ := by
  have k:j≠(!j):=by cases j <;> decide
  rw [rate,body_pair,Axial.add,Axial.add,Axial.scale,Axial.scale,
    selfSlide,otherSlide k,otherSlide k,smul_zero,zero_add,add_zero]

lemma around (m : Data) (t : Edge) (j : Bool) (ℓ x : V ℝ) (a b : ℝ) :
    axis t (!j) (rate m t j ℓ x a b).pair=b • x+SpinRates.drift x (turn m t j ℓ) := by
  have k:(!j)≠j:=by cases j <;> decide
  rw [rate,body_pair,Axial.add,Axial.add,Axial.scale,Axial.scale,
    selfSlide,selfSlide,otherSlide k,smul_zero,zero_add]

lemma aligns (m : Data) (t : Edge) (j : Bool) (a b : ℝ) (o : ℓ ⋆₃ x=0) :
    Aligned t j ℓ (rate m t j ℓ x a b).pair := by
  rw [Aligned,along,around,scaled_cross,cross_self,smul_zero,dot_add,
    dot_mul,o,drift_dot,mul_zero,zero_add]
  exact ⟨rfl,rfl⟩

end
end Three.PhaseRates
