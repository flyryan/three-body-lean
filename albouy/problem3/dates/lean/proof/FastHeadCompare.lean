import FastHeadPartial
import FastHeadWitness

/-! Differentiate the cleared identity in the shorter list at an arbitrary date. -/
namespace Three.FastHead
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid MvPolynomial
variable {m : Data} {n : ℕ} {b : Fin (n+1) → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {x : ℝ → Block n} {F G P Q : Code (n+1)} {l r d : ℝ}
variable {z : Snapshot} {t : ℝ}

theorem first_rate (H : Region m S) (h : Pair m b F P) (k : Pair m b G Q)
    (u : Runs m S (Fin.tail b) I x) (o : IsOpen I) (j : t ∈ I)
    (a : Separate S F G) (i : drift S d F G P Q) :
    ∀ z ∈ S, b 0 * observe (relative z)
      (LevelRatio.bracket m (FastGrid.head (x t) G) (FastGrid.head (x t) F)) =
        d * observe (relative z) (FastGrid.head (x t) G) ^ 2 := by
  intro z p
  have e := H.valid z p
  let r : ℝ → Block (n+1) := fun s => Fin.cons z (x s)
  have s := (tail_motion h u e j).mul_const (value (r t) G)
  have v := (tail_motion k u e j).mul_const (value (r t) F)
  have eq : (fun y => value (r y) G * value (r t) F) =ᶠ[𝓝 t]
      (fun y => value (r y) F * value (r t) G) := by
    filter_upwards [o.mem_nhds j] with y q
    exact (a z p _ _ (u.stays y q) (u.stays t j)).symm
  have e' := (s.congr_of_eventuallyEq eq).unique v
  dsimp only [r] at e'
  rw [LevelRatio.bracket,map_sub,map_mul,map_mul,head_read e,head_read e]
  linear_combination i _ (join p (u.stays _ j)) - e'

end
end Three.FastHead
