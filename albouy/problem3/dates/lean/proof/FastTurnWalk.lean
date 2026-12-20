import FastTurnRide

/-! Carry a local differential equation around the limiting ellipse without dividing at any intermediate date. -/
namespace Three.FastTurn
noncomputable section
open Filter Topology Set PoleClock FastMesh FastRow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}
variable {a b c d P : ℝ} {K : E → E}

theorem carries (l : Lap O K x) (j : c ≠ 0)
    (m : Row O M f) (n : Row O M g)
    (w : ∀ v ∈ M, AnalyticOnNhd ℝ v (Ioo a b))
    (h : Sliding c K x (Ioo a b) f g) :
    Together a b (l.shift c l.period) (f (0,x)) (g (0,x)) := by
  intro t i k u p q
  let γ := l.ride c t u
  have r : AnalyticOnNhd ℝ (num f g ∘ γ) (Icc 0 l.period) := by
    intro s d
    exact (both m n w (l.inside s) (l.shifted i k s d)
      (l.shifted p q s d)).1.comp (f:=γ) (x:=s) (l.analytic_ride c t u s)
  have b' : AnalyticOnNhd ℝ (den g ∘ γ) (Icc 0 l.period) := by
    intro s d
    exact (both m n w (l.inside s) (l.shifted i k s d)
      (l.shifted p q s d)).2.comp (f:=γ) (x:=s) (l.analytic_ride c t u s)
  have e : Tendsto (fun s => t+l.shift c s) (𝓝 0) (𝓝 t) := by
    simpa only [l.begin_at,add_zero] using
      ((l.analytic c 0).continuousAt.tendsto.const_add t)
  have v : Tendsto (fun s => u+l.shift c s) (𝓝 0) (𝓝 u) := by
    simpa only [l.begin_at,add_zero] using
      ((l.analytic c 0).continuousAt.tendsto.const_add u)
  have y : ∀ᶠ s in 𝓝 (0:ℝ), Still (num f g ∘ γ) (den g ∘ γ) s := by
    filter_upwards [l.toCycle.near.eventually h,e.eventually (isOpen_Ioo.eventually_mem i),
      v.eventually (isOpen_Ioo.eventually_mem p)] with s d r₁ r₂
    obtain ⟨i₁,i₂⟩ := both m n w (l.inside s) r₁ r₂
    exact along (γ:=γ) i₁ i₂ (l.run_ride j t u s) (d _ r₁ _ r₂)
  have p' := closed y isPreconnected_Icc r b' (left_mem_Icc.mpr l.len.le)
    (right_mem_Icc.mpr l.len.le)
  simpa only [Function.comp_apply,γ,l.start_ride,l.end_ride,num,den] using p'

end
end Three.FastTurn
