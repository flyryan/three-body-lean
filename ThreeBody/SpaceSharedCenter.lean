module

public import ThreeBody.SpaceSharedDirection

/-! # Logarithmic search on precomputed centers using one-way error tests -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Horizon
namespace Shared
open Steps
variable {M : Masses} {z : ℝ → Phase} {e s u h t b d T L ε : ℝ} {A B I : Sphere}
  {m j k N : ℕ} {l r : ℚ} {back : Bool} {P : Plan} {x y : E} {X V : Triple3}
  {i : Choices} {D : Set ℝ} {f : ℝ → Triple3}

variable {C : Cache Sphere}

def Protected (M : Masses) (e : ℝ) (z : ℝ → Phase) (b T : ℝ) :=
  ∀ t : ℝ, |stamp (globe M e z t)| ≤ |T| →
    b ≤ (globe M e z t).2.2 ∧ b ≤ barrier (globe M e z t)

lemma earlier_time (H : Run M e z) (ht : stamp (globe M e z s) = T)
    (h₀ : 0 ≤ along back t) (h₁ : along back t ≤ along back s) :
    |stamp (globe M e z t)| ≤ |T| := by
  have hz : along back 0 = 0 := by cases back <;> simp [along]
  have h := clock_order H (read_zero H) (hz.le.trans h₀)
  have h' := clock_order H (T := stamp (globe M e z t)) rfl h₁
  rw [ht] at h'
  rw [←along_abs back,abs_of_nonneg (hz.ge.trans h),←along_abs back T]
  exact h'.trans (le_abs_self _)

lemma Accurate.origin (hc : Accurate P M e (pack (z 0) 0) C)
    (H : Run M e z) (back : Bool) (hj : j ≤ P.steps) :
    ‖globe M e z (Steps.center (width M e) back j) - (C.page back j).1‖ ≤
      (1/2:ℝ)^P.bits :=
  ((block_dev _).trans (hc.center H back hj)).trans
    ((allowance_bound (hj.trans (Nat.le_succ _)) P.bits).le.trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)))

def centerTest (P : Plan) (C : Cache Sphere) (T : ℝ) (back : Bool) (j : ℕ) :=
  prior back T ((1/2:ℝ)^P.bits) (C.page back j).1

theorem center_cut (H : Run M e z) (hp : Fits P M e T ε b L)
    (hC : Accurate P M e (pack (z 0) 0) C) (hw : Protected M e z b T)
    (ht : stamp (globe M e z s) = T) (hk : k ≤ P.steps)
    (hd : |along back s - (k:ℝ)*pitch (width M e)| ≤ pitch (width M e)/2) :
    Separates (centerTest P C T back) P.steps k := by
  have h₀ := width_pos M e
  have h₁ := (hw s (by rw [ht])).2
  refine ⟨hk,?_,?_⟩
  · intro j hj
    have hg := prior_center h₀ hp.fine.small hj hd
    have hh : 0 ≤ along back (Steps.center (width M e) back j) := by
      rw [along_center]
      exact mul_nonneg (by positivity) (pitch_pos h₀).le
    have h₂ := (hw _ (earlier_time H ht hh
      (sub_nonneg.mp ((mul_nonneg (by positivity) hp.fine.mesh.le).trans hg)))).1
    exact prior_true hp.fine (by linarith only [h₂,hp.fine.pos] :
      b/2 ≤ (globe M e z (Steps.center (width M e) back j)).2.2)
      (hC.origin H back (hj.le.trans hk)) (clock_lead H hp.fine.pos hp.fine.mesh h₁ ht hg)
  intro j hj hl
  exact prior_false (globe_positive _ _ _ _) (hC.origin H back hj)
    (clock_order H ht (following_center h₀ hl hd))

end Shared
end Horizon

end ThreeBody.Space
