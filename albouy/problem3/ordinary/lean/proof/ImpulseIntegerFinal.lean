import ImpulseIntegerShift

/-! A uniform-in-masses seed and a neighborhood of full derivative rank at each fixed mass list. -/
namespace Three.ImpulseInteger
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge

variable (m : Data)

lemma lengths : RealPhase.dist points .x = 4 ∧ RealPhase.dist points .y = 13 ∧
    RealPhase.dist points .z = 15 := by
  refine ⟨?_,?_,?_⟩
  · rw [RealPhase.dist,qx,Real.sqrt_eq_iff_mul_self_eq (RealPhase.sq_nonneg _) (by norm_num)]
    norm_num [dot3]
  · rw [RealPhase.dist,qy,Real.sqrt_eq_iff_mul_self_eq (RealPhase.sq_nonneg _) (by norm_num)]
    norm_num [dot3]
  · rw [RealPhase.dist,qz,Real.sqrt_eq_iff_mul_self_eq (RealPhase.sq_nonneg _) (by norm_num)]
    norm_num [dot3]

/-- At this integer seed, and in a neighborhood at each fixed mass list,
the projected impulse admits no nontrivial vanishing first variation
on the slice, for any twelve distinct real shifts. -/
theorem rank_near : ∀ᶠ p in 𝓝 seed,
    (∀ s t : ℝ, Apart (p.1 + s • PathForce.A m p.2 + t • p.2)) ∧
    (∀ s : Fin 12 → ℝ, Function.Injective s →
      DifferentiableAt ℝ (ImpulseBridge.row m s) p ∧
      Function.Injective (fun i => fderiv ℝ (ImpulseBridge.row m s) p (slice p.2 i))) := by
  exact (eligible_near (meets m)).mono fun _ g =>
    ⟨g.freedom,fun s d => ⟨g.diff s,g.rank d⟩⟩

theorem seed_rank {s : Fin 12 → ℝ} (h : Function.Injective s) :
    Function.Injective (fun i => fderiv ℝ (ImpulseBridge.row m s) seed (slice speeds i)) :=
  (meets m).rank h

lemma seed_away : Apart points ∧ Apart speeds := by
  constructor
  · intro e
    cases e <;> norm_num [lengths.1,lengths.2.1,lengths.2.2]
  · intro e
    cases e <;> norm_num [dx,dy,dz]

end
end Three.ImpulseInteger
