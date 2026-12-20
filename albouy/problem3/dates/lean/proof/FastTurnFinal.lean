import FastTurnWalk

/-! A short return forces the anchored numerator to vanish throughout the interval. -/
namespace Three.FastTurn
noncomputable section
open Filter Topology Set PoleClock FastMesh FastRow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}
variable {a b c d P : ℝ} {K : E → E}

theorem absolute {F G : ℝ → ℝ} (h : Together a b d F G) :
    Together a b |d| F G := by
  rcases le_total 0 d with u|u
  · rwa [abs_of_nonneg u]
  rw [abs_of_nonpos u]
  intro t i k v m j
  have p := h (t + -d) k (by simpa using i) (v + -d) j (by simpa using m)
  simpa using p.symm

theorem limit (p : M.FG) (w : ∀ v ∈ M, AnalyticOnNhd ℝ v (Ioo a b))
    (q : a < b) (z : NoAffine a b M) :
    ∃ d : ℝ, 0 < d ∧ ∀ {O : Set E} {K : E → E} {x : E} (l : Lap O K x)
      {c : ℝ}, c ≠ 0 → |l.shift c l.period| < d →
      ∀ {f g}, Row O M f → Row O M g → Sliding c K x (Ioo a b) f g →
        ∀ v ∈ Ioo a b, g (0,x) v ≠ 0 → f (0,x) v = 0 →
          ∀ t ∈ Ioo a b, f (0,x) t = 0 := by
  obtain ⟨e,h,m⟩ := translation p (fun _ k => (w _ k).continuousOn) q z
  refine ⟨e,h,?_⟩
  intro R D y l k j r A B i u d v h₁ h₂ h₃ t ht
  have act : Active a b (B (0,y)) := active (w _ (u.mem _)) ⟨v,h₁,h₂⟩
  obtain ⟨l',z'⟩ := m _ (abs_pos.mpr (l.shift_ne j)) r _ (i.mem _) _ (u.mem _) act
    (absolute (carries l j i u w d))
  have x' := z' v h₁
  rw [h₃] at x'
  have y' := (mul_eq_zero.mp x'.symm).resolve_right h₂
  rw [z' _ ht,y',zero_mul]

end
end Three.FastTurn
