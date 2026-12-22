import PhaseKineticBalance

/-! The rotating vector cannot vanish and its angular part is prescribed. -/
namespace Three.PhaseKinetic
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {a b₀ : ℝ}


def turn (m : Data) (t : Edge) (j : Bool) (ℓ : V ℝ) :=
  (mu m t (!j))⁻¹ • ℓ

lemma scales (m : Data) (t : Edge) (j : Bool) (ℓ : V ℝ) :
    mu m t (!j) • turn m t j ℓ=ℓ :=
  smul_inv_smul₀ (positive m t (!j)).ne' _

lemma turns (m : Data) (t : Edge) (j : Bool) (l : ℓ≠0) : turn m t j ℓ≠0 := by
  intro f
  exact l ((scales m t j ℓ).symm.trans (by rw [f,smul_zero]))

theorem spin_iff (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : m.Centered r.1) (v : Sector t j ℓ r) :
    m.angular r.1 r.2=ℓ ↔
      axis t (!j) r.1.pair ×₃ axis t (!j) r.2.pair=turn m t j ℓ := by
  have u:=PhaseExclusion.fixed l v
  unfold SpinAxis.Fixed at u
  rw [spin w a _ j,u,smul_zero,zero_add]
  exact ⟨fun k=>smul_right_injective (V ℝ) (positive m t (!j)).ne'
    (k.trans (scales m t j ℓ).symm),fun k=>by rw [k,scales]⟩

theorem moving (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : r∈m.shell h ℓ) (v : Sector t j ℓ r) : axis t (!j) r.1.pair≠0 := by
  intro z
  have e:=(spin_iff l w a.1.2.1 v).mp a.2.2
  rw [z,zero_cross] at e
  exact turns m t j l e.symm

end
end Three.PhaseKinetic
