import SpinRangeBound

/-! Every real energy and every positive squared angular momentum fits some member of the sequence. -/
namespace Three.SpinRange
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField SpinEnergy ImpulseSpan Filter Topology
variable {m : Data} {K : Subfield ℝ} {d h w x u : ℝ} {k : ℕ}


theorem range (m : Data) (h : ℝ) (v : 0 < w) :
    ∃ k : ℕ, fits m (template k) h w := by
  obtain ⟨k,b⟩ := exists_nat_gt
    ((-(4*m.kinetic (m.body speeds)*(h*w)))/growth m)
  have l := (div_lt_iff₀ (growth_pos m)).mp b
  rw [mul_comm _ (growth m)] at l
  have f := lt_of_lt_of_le l (estimate m k)
  refine ⟨k,v,nonzero m k,?_⟩
  rw [neg_mul]
  exact (neg_le.mp f.le)

theorem arbitrary (m : Data) (h : ℝ) (v : 0 < w) :
    ∃ k : ℕ, ∃ d, FixedEnergy.feasible m (template k) h d ∧
      momentum m (FixedEnergy.start m (template k) h d) = w ∧
      m.energy (FixedEnergy.start m (template k) h d).1
        (FixedEnergy.start m (template k) h d).2 = h := by
  obtain ⟨k,a⟩ := range m h v
  exact ⟨k,_,feasible (passes m k) a,realize (passes m k) a,
    FixedEnergy.hit (passes m k) (feasible (passes m k) a)⟩

end
end Three.SpinRange
