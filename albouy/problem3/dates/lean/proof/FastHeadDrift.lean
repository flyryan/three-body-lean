import FastHeadRegion

/-! A nonzero constant rate would give a rational expression for time. -/
namespace Three.FastHead
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid MvPolynomial
variable {m : Data} {S : Set Snapshot} {f g : Phase} {b d : ℝ}

theorem Region.unscale (H : Region m S) (w : b ≠ 0) (v : g ∉ equationsOf S)
    (i : ∀ z ∈ S, b * observe (relative z) (LevelRatio.bracket m g f) =
      d * (observe (relative z) g)^2) :
    d = 0 ∧ ∃ a : ℝ, f - sc a * g ∈ equationsOf S := by
  have t : d = 0 := by
    by_contra u
    have e : sc d * g ∈ equationsOf S := by
      apply H.clock (sc b * f) (sc d * g)
      rintro _ ⟨z,p,rfl⟩
      have j := i z p
      rw [LevelRatio.bracket,map_sub,map_mul,map_mul] at j
      have dc : ∀ r : ℝ, m.derivative (sc r) = 0 := m.Dconst
      rw [prodD m.law,prodD m.law,dc,dc,zero_mul,zero_mul,zero_add,zero_add]
      simp only [map_sub,map_mul,map_pow,read_scalar (H.valid _ p)]
      linear_combination d * j
    apply v
    rintro _ ⟨z,p,rfl⟩
    have j := e _ ⟨z,p,rfl⟩
    rw [map_mul,read_scalar (H.valid _ p)] at j
    exact (mul_eq_zero.mp j).resolve_left u
  refine ⟨t,H.fixed v ?_⟩
  rintro _ ⟨z,p,rfl⟩
  have j := i z p
  rw [t,zero_mul] at j
  exact (mul_eq_zero.mp j).resolve_left w

end
end Three.FastHead
