import FixedEnergySeveral
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Feasible sizes form a nonempty open interval, even at negative energy. -/
namespace Three.FixedEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField KeplerScale Filter Topology
variable {m : Data} {p : State} {d h x : ℝ} {n : ℕ} {c : Fin n → ℝ}


theorem interval (m : Data) (p : State) (h : ℝ) :
    IsOpen {d : ℝ | feasible m p h d} :=
  (isOpen_lt (f:=fun _ : ℝ => (0:ℝ)) continuous_const continuous_id).inter
    (isOpen_lt (f:=fun _ : ℝ => -ScaleFamily.potential m p) (g:=fun d => h*d)
      continuous_const (by fun_prop))

theorem small (e : ImpulseBridge.Eligible m p) (h : ℝ) {ε : ℝ} (a : 0 < ε) :
    ∃ d < ε, feasible m p h d := by
  have k := (ScaleFamily.positive e).2
  by_cases j : h < 0
  · obtain ⟨d,v,g⟩ := exists_between (lt_min a (div_pos k (neg_pos.mpr j)))
    obtain ⟨b,w⟩ := lt_min_iff.mp g
    have t := (lt_div_iff₀ (neg_pos.mpr j)).mp w
    exact ⟨d,b,v,by linarith⟩
  obtain ⟨d,v,g⟩ := exists_between a
  exact ⟨d,g,v,lt_of_lt_of_le (neg_neg_of_pos k) (mul_nonneg (not_lt.mp j) v.le)⟩

theorem avoid {B : Set ℝ} (b : B.Countable) (g : feasible m p h d)
    {U : Set ℝ} (j : IsOpen U) (w : d ∈ U) :
    ∃ x ∈ U, feasible m p h x ∧ x ∉ B := by
  obtain ⟨x,y,a,v⟩ := (b.dense_compl ℝ).exists_mem_open
    (j.inter (interval m p h)) ⟨d,w,g⟩
  exact ⟨x,a,v,y⟩

end
end Three.FixedEnergy
