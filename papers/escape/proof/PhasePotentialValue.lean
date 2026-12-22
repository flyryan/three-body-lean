import PhasePotentialComparison

/-! Newtonian potential in the two measured lengths, with all three base labelings. -/
namespace Three.PhasePotential
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}


def core (m : Data) (t : Edge) := m.G*twin m t*twin m t
def flank (m : Data) (t : Edge) := 4*m.G*twin m t*apex m t
def sum (m : Data) (t : Edge) := core m t+flank m t

lemma core_pos (m : Data) (t : Edge) : 0<core m t :=
  mul_pos (mul_pos m.hG (Axial.positive _ _)) (Axial.positive _ _)

lemma flank_pos (m : Data) (t : Edge) : 0<flank m t :=
  mul_pos (mul_pos (mul_pos (by norm_num) m.hG) (Axial.positive _ _)) (Axial.positive _ _)

lemma sum_pos (m : Data) (t : Edge) : 0<sum m t :=
  add_pos (core_pos _ _) (flank_pos _ _)

theorem value (w : twin m t=Jacobi.opposite m (Axial.right t)) (z : m.Centered P)
    (k : B t P.pair ⋆₃ Axial.H t P.pair=0) :
    m.potential P=core m t/RealPhase.dist P.pair t+flank m t/span t P.pair := by
  rw [←m.centered_body z,Place.energy_q,body_pair]
  have f (i : Edge) (e : i≠t) : RealPhase.dist P.pair i=span t P.pair/2 :=
    by linarith only [equal k i e]
  have a:=f (Axial.left t) (by cases t <;> decide)
  have b:=f (Axial.right t) (by cases t <;> decide)
  cases t <;>
    simp only [core,flank,twin,apex,Axial.left,Axial.right,Jacobi.opposite] at w a b ⊢ <;>
    rw [w,a,b] <;> simp only [div_eq_mul_inv,mul_inv_rev,inv_inv] <;> ring

end
end Three.PhasePotential
