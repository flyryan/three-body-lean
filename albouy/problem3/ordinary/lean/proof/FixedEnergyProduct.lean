import FixedEnergyLevel

/-! One countable exceptional set of energy times length handles every nonzero energy at once. -/
namespace Three.FixedEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField KeplerScale Filter Topology
variable {m : Data} {p : State} {d h x : ℝ} {n : ℕ} {c : Fin n → ℝ}


theorem product (e : ImpulseBridge.Eligible m p) (a : ∀ i, 0 < c i) (o : StrictMono c) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ h d : ℝ, feasible m p h d → h*d ∉ B →
      KeplerScale.Law m (start m p h d) c := by
  obtain ⟨T,w,l⟩ := ScaleFinish.scales ScaleRay.Path.speed e a o
  refine ⟨ScaleFamily.budget m p '' T,w.image _,?_⟩
  intro h d g b
  obtain ⟨f,k⟩ := ScaleFamily.reaches e g.2
  rw [as_scale g]
  exact KeplerScale.transfer (Real.sqrt_pos.mpr g.1)
    (KeplerScale.rule ScaleRay.Path.speed (l _ f (fun t => b ⟨_,t,k⟩)))

theorem every (e : ImpulseBridge.Eligible m p) (a : ∀ i, 0 < c i) (o : StrictMono c) :
    ∀ h : ℝ, h ≠ 0 → ∃ B : Set ℝ, B.Countable ∧ ∀ d : ℝ,
    feasible m p h d → d ∉ B → KeplerScale.Law m (start m p h d) c := by
  obtain ⟨T,w,l⟩ := product e a o
  intro h b
  refine ⟨(fun z : ℝ => z/h) '' T,w.image _,?_⟩
  intro d g k
  exact l h d g (fun t => k ⟨h*d,t,by change h*d/h=d; rw [mul_comm,mul_div_cancel_right₀ _ b]⟩)

end
end Three.FixedEnergy
