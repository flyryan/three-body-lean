import FixedEnergySizes

/-! Any fixed nonzero total energy, all degrees, almost every feasible size on each eligible shape. -/
namespace Three.FixedEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField KeplerScale Filter Topology
variable {m : Data} {p : State} {d h x : ℝ} {n : ℕ} {c : Fin n → ℝ}


theorem sizes {ι : Type} [Countable ι] (r : ι → ℕ) (C : ∀ i, Fin (r i) → ℝ)
    (e : ImpulseBridge.Eligible m p) (a : ∀ i j, 0 < C i j) (o : ∀ i, StrictMono (C i))
    (k : h ≠ 0) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ d, feasible m p h d → d ∉ B →
      Complete m p h d ∧ ∀ i, KeplerScale.Law m (start m p h d) (C i) := by
  obtain ⟨T,w,l⟩ := together r C e a o
  refine ⟨(fun z : ℝ => z/h) '' T,w.image _,?_⟩
  intro d g b
  exact l h d g (fun t => b ⟨h*d,t,by change h*d/h=d; rw [mul_comm,mul_div_cancel_right₀ _ k]⟩)

theorem nearby {ι : Type} [Countable ι] (r : ι → ℕ) (C : ∀ i, Fin (r i) → ℝ)
    (e : ImpulseBridge.Eligible m p) (a : ∀ i j, 0 < C i j) (o : ∀ i, StrictMono (C i))
    (k : h ≠ 0) {U : Set ℝ} (j : IsOpen U) (g : feasible m p h d) (w : d ∈ U) :
    ∃ x ∈ U, feasible m p h x ∧ Complete m p h x ∧
      ∀ i, KeplerScale.Law m (start m p h x) (C i) := by
  obtain ⟨B,f,l⟩ := sizes r C e a o k
  obtain ⟨x,y,z,b⟩ := avoid f g j w
  exact ⟨x,y,z,l x z b⟩

theorem witness (e : ImpulseBridge.Eligible m p) (k : h ≠ 0) {ε : ℝ} (a : 0 < ε) :
    ∃ d < ε, feasible m p h d ∧ Complete m p h d ∧
    ∃ I Q V, (0:ℝ) ∈ I ∧ (Q 0,V 0) = start m p h d ∧ m.CartesianMotion I Q V := by
  obtain ⟨d,b,g⟩ := small e h a
  obtain ⟨x,y,z,l,_⟩ := nearby (fun _ : Unit => 1) (fun _ => ScaleFinish.once) e
    (fun _ _ => one_pos) (fun _ i j u => by omega) k (isOpen_Iio (a:=ε)) g b
  exact ⟨x,y,z,l,launchable e z⟩

end
end Three.FixedEnergy
