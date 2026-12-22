import PhaseKineticDrift

/-! Energy at a rotating position as a transverse cost and two nonnegative squares. -/
namespace Three.PhaseKinetic
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {a b₀ : ℝ}


def extra (m : Data) (t : Edge) (j : Bool) (ℓ x : V ℝ) (a b : ℝ) :=
  mu m t j*(ℓ ⋆₃ ℓ)*a^2+mu m t (!j)*(x ⋆₃ x)*b^2

lemma expansion (m : Data) (t : Edge) (j : Bool) (ℓ x : V ℝ) (a b : ℝ) :
    let d:=SpinRates.drift x (turn m t j ℓ)
    mu m t j*((a • ℓ) ⋆₃ (a • ℓ))+
      mu m t (!j)*((b • x+d) ⋆₃ (b • x+d))=
      extra m t j ℓ x a b+mu m t (!j)*(d ⋆₃ d) := by
  dsimp only
  rw [add_dot,dot_add,dot_add,mul_dot,dot_mul,mul_dot,dot_mul,mul_dot,dot_mul,
    dot_comm (SpinRates.drift x _) x,SpinRates.perpendicular,extra]
  ring

theorem energy_iff (w : twin m t=Jacobi.opposite m (Axial.right t))
    (v : m.Centered U) (n : x≠0) (o : ℓ ⋆₃ x=0)
    (g : axis t j U.pair=a • ℓ)
    (d : axis t (!j) U.pair=b₀ • x+SpinRates.drift x (turn m t j ℓ)) (P : Triple) :
    m.energy P U=h ↔
      extra m t j ℓ x a b₀=2*(h+m.potential P-toll m t j ℓ/(x ⋆₃ x)) := by
  have y:=kinetic w v j
  have f:=expansion m t j ℓ x a b₀
  dsimp only at f
  rw [g,d,f,drift_sq _ _ _ n o,mul_div_assoc] at y
  rw [Data.energy]
  constructor <;> intro e <;> linarith only [e,y]

end
end Three.PhaseKinetic
