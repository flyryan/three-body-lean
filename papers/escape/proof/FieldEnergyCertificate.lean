import FieldEnergyFactor

/-! A single specified motion at prescribed energy, for every clock in the data field. -/
namespace Three.FieldEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleScalar Filter Topology
variable {m : Data} {p : State} {q v : Point} {K : Subfield ℝ} {d h x : ℝ} {n : ℕ} {c : Fin n → ℝ}


def AtSize (K : Subfield ℝ) (m : Data) (p : State) (h d : ℝ) :=
  let r := FixedEnergy.start m p h d
  FixedEnergy.feasible m p h d ∧ FixedEnergy.Complete m p h d ∧
  (∃ I Q V, (0:ℝ) ∈ I ∧ (Q 0,V 0) = r ∧ m.CartesianMotion I Q V) ∧
  ∀ {n : ℕ} (c : Fin n → ℝ), (∀ i, c i ∈ K) → (∀ i, 0 < c i) →
    StrictMono c → KeplerScale.Law m r c

theorem certifies (b : ScaleScalar.Mass K m) (u : Geometry K q v)
    (e : ImpulseBridge.Eligible m (q,v)) (g : FixedEnergy.feasible m (q,v) h d)
    (t : Transcendental K (h*d)) :
    AtSize K m (q,v) h d := by
  refine ⟨g,covers b u e g t,FixedEnergy.launchable e g,?_⟩
  intro n c
  exact clocks b u e g t

theorem exact_product (b : ScaleScalar.Mass A m)
    (u : ∀ i, q i ∈ A) (w : ∀ i, v i ∈ A)
    (e : ImpulseBridge.Eligible m (q,v)) (g : FixedEnergy.feasible m (q,v) h d)
    (t : Transcendental ℚ (h*d)) :
    AtSize A m (q,v) h d :=
  certifies b (ScaleScalar.geometry u w) e g (ScaleScalar.irrational t)

theorem algebraic_energy (b : ScaleScalar.Mass A m) (u : Geometry A q v)
    (e : ImpulseBridge.Eligible m (q,v)) (g : FixedEnergy.feasible m (q,v) h d)
    (l : h ∈ A) (k : h ≠ 0) (t : Transcendental ℚ d) :
    AtSize A m (q,v) h d := by
  apply certifies b u e g
  apply ScaleScalar.irrational
  intro j
  have r := div_mem (in_A.mpr j) l
  rw [mul_div_cancel_left₀ _ k] at r
  exact t (in_A.mp r)

end
end Three.FieldEnergy
