import PlaneRatioMotion

/-! Every rational first integral is constant on each prescribed plane at every compatible energy and angular momentum. -/
namespace Three.PlaneRatio
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame PlaneGap PlaneRead Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {A : Axes n} {w x y : Coord} {r : Snapshot} {S : Set Snapshot} {f g : Phase}


theorem no_integral (l : compatible n ℓ) (v : g ∉ equationsOf (slice m h ℓ n))
    (a : along m h ℓ n g f) :
    ∃ c : ℝ, ∀ r ∈ slice m h ℓ n, observe (relative r) f = c * observe (relative r) g := by
  obtain ⟨c,w⟩ := constant l v (identity l v a)
  refine ⟨c,?_⟩
  intro r u
  have z := w _ ⟨r,u,rfl⟩
  rw [map_sub,map_mul,read_scalar u.1.1,sub_eq_zero] at z
  exact z

theorem same_value (l : compatible n ℓ) (a : along m h ℓ n g f)
    (u : r ∈ slice m h ℓ n) (j : observe (relative r) g ≠ 0)
    {z : Snapshot} (q : z ∈ slice m h ℓ n) (b : observe (relative z) g ≠ 0) :
    observe (relative r) f / observe (relative r) g =
    observe (relative z) f / observe (relative z) g := by
  obtain ⟨c,k⟩ := no_integral l (fun i => j (i _ ⟨_,u,rfl⟩)) a
  rw [k r u,k z q,mul_div_cancel_right₀ _ j,mul_div_cancel_right₀ _ b]

end
end Three.PlaneRatio
