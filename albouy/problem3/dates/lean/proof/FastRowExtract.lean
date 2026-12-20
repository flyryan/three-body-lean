import FastRowTail

/-! Choose a single order on a parameter patch for every time, extending coefficients on the full domain. -/
namespace Three.FastRow
noncomputable section
open Filter Topology Set PoleClock
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}

theorem Row.inductOrder {n : ℕ} {u : ℝ → ℝ} (op : IsOpen U)
    (su : U ⊆ O) (a : Row O M f) (b : x ∈ U) (m : t ∈ J)
    (c : ContinuousAt u 0) (e : u 0 ≠ 0)
    (w : ∀ᶠ s : ℝ in 𝓝[>] 0, f (s,x) t = s^n * u s) :
    ∃ k g, Row O M g ∧ Stripped U J k f g ∧ ∃ y ∈ U, ∃ v ∈ J, g (0,y) v ≠ 0 := by
  induction n generalizing f with
  | zero =>
    have j : Tendsto (fun s => f (s,x) t) (𝓝[>] (0:ℝ)) (𝓝 (f (0,x) t)) :=
      (((a.slice t).analytic (su b)).comp (f:=fun s : ℝ => (s,x)) (x:=(0:ℝ))
        (analyticAt_id.prod analyticAt_const)).continuousAt.continuousWithinAt
    have r : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := c.continuousWithinAt (s:=Ioi (0:ℝ))
    have p := tendsto_nhds_unique j (r.congr' (by
      filter_upwards [w] with s h using by simpa only [pow_zero,one_mul] using h.symm))
    exact ⟨0,f,a,.refl U J f,x,b,t,m,by rw [p];exact e⟩
  | succ n ih =>
    by_cases d : ∃ y ∈ U, ∃ v ∈ J, f (0,y) v ≠ 0
    · exact ⟨0,f,a,.refl U J f,d⟩
    push Not at d
    obtain ⟨r,v,h⟩ := a.tail
    have g : Tendsto (fun s : ℝ => (s,x)) (𝓝[>] 0) (𝓝 (0,x)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ)) tendsto_id).prodMk_nhds
        tendsto_const_nhds
    obtain ⟨k,l,r₁,r₂,r₃⟩ := ih v (by
      filter_upwards [w,g.eventually (h _ (su b)),self_mem_nhdsWithin] with s p q hs
      change (0:ℝ) < s at hs
      apply mul_left_cancel₀ hs.ne'
      have u' := q t
      rw [u',d _ b _ m,zero_add,pow_succ] at p
      rw [p]
      ring)
    exact ⟨k+1,l,r₁,h.more op su d r₂,r₃⟩

theorem Row.extract (op : IsOpen U) (su : U ⊆ O) (a : Row O M f) (m : t ∈ J)
    (v : Visible U (fun z => f z t)) :
    ∃ k g, Row O M g ∧ Stripped U J k f g ∧ ∃ y ∈ U, ∃ v ∈ J, g (0,y) v ≠ 0 := by
  obtain ⟨x,b,h⟩ := v
  have k : AnalyticAt ℝ (fun s : ℝ => f (s,x) t) 0 :=
    ((a.slice t).analytic (su b)).comp (f:=fun s : ℝ => (s,x)) (x:=(0:ℝ))
      (analyticAt_id.prod analyticAt_const)
  obtain ⟨n,u,j,g,w⟩ := k.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h
  exact a.inductOrder (n:=n) op su b m j.continuousAt g (by
    simpa only [sub_zero,smul_eq_mul] using w.filter_mono nhdsWithin_le_nhds)

end
end Three.FastRow
