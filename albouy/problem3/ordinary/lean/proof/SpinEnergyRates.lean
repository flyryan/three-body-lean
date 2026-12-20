import SpinEnergyScalar

/-! Countable exceptional products for all clock lists drawn from a fixed countable set. -/
namespace Three.SpinEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleFamily ScaleScalar Filter Topology
variable {m : Data} {p : State} {q v : Point} {K : Subfield ℝ} {d h w x : ℝ} {r : Snapshot}


def Runs (m : Data) (r : Snapshot) (D : Set ℝ) :=
  m.Valid r ∧ KeplerScale.Law m r ScaleFinish.once ∧
    ∀ {n : ℕ} (c : Fin n → ℝ), (∀ i, c i ∈ D) → (∀ i, 0 < c i) →
      StrictMono c → KeplerScale.Law m r c

def ClockSeries (D : Set ℝ) :=
  {z : Σ n : ℕ, Fin n → D // (∀ i, 0 < (z.2 i : ℝ)) ∧
    StrictMono (fun i => (z.2 i : ℝ))}

variable {D : Set ℝ}

theorem exceptional (e : ImpulseBridge.Eligible m p) (l : D.Countable) :
    ∃ T : Set ℝ, T.Countable ∧ ∀ h d, FixedEnergy.feasible m p h d → h*d ∉ T →
      Runs m (FixedEnergy.start m p h d) D := by
  let : Countable D := l.to_subtype
  let : Countable (ClockSeries D) := by unfold ClockSeries;infer_instance
  let r : ClockSeries D → ℕ := fun u => u.val.1
  let c : ∀ i, Fin (r i) → ℝ := fun i j => (i.val.2 j : ℝ)
  obtain ⟨B,k,v⟩ := FixedEnergy.together r c e (fun i => i.property.1) (fun i => i.property.2)
  obtain ⟨A,a,s⟩ := FixedEnergy.product e (c:=ScaleFinish.once)
    (fun _ => one_pos) (fun i j t => by omega)
  refine ⟨A ∪ B,a.union k,?_⟩
  intro h d g b
  refine ⟨FixedEnergy.ordinary e g,s h d g (fun y => b (Or.inl y)),?_⟩
  intro n f z j t
  let i : ClockSeries D := ⟨⟨n,fun i => ⟨f i,z i⟩⟩,j,t⟩
  exact (v h d g (fun y => b (Or.inr y))).2 i

end
end Three.SpinEnergy
