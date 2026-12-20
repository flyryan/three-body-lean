import PoleClockRemainder

/-! Extract a common power of inverse distance across the analytic chart. -/
namespace Three.PoleClock
noncomputable section
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O : Set E} {f g : ℝ × E → ℝ} {x : E}


def Factor (O : Set E) (n : ℕ) (f g : ℝ × E → ℝ) :=
  ∀ x ∈ O, ∀ᶠ z in 𝓝 ((0:ℝ),x), f z = z.1^n * g z

def Visible (O : Set E) (f : ℝ × E → ℝ) :=
  ∃ x ∈ O, ¬∀ᶠ s : ℝ in 𝓝 0, f (s,x) = 0

omit [NormedSpace ℝ E] in
theorem succ_step {k : ℕ} {r : ℝ × E → ℝ} (o : IsOpen O)
    (p : Remainder O f g) (w : ∀ y ∈ O, f (0,y) = 0) (i : Factor O k g r) :
    Factor O (k+1) f r := by
  intro y u
  filter_upwards [p y u,i y u,continuousAt_snd.eventually (o.eventually_mem u)] with z a b c
  rw [a,b,w _ c]
  ring

theorem Ready.peel {n : ℕ} {u : ℝ → ℝ} (o : IsOpen O) (a : Ready O f)
    (b : x ∈ O) (t : ContinuousAt u 0) (e : u 0 ≠ 0)
    (w : ∀ᶠ s : ℝ in 𝓝[>] 0, f (s,x) = s^n * u s) :
    ∃ k g, Ready O g ∧ Factor O k f g ∧ ∃ y ∈ O, g (0,y) ≠ 0 := by
  induction n generalizing f with
  | zero =>
    have j : Tendsto (fun s => f (s,x)) (𝓝[>] (0:ℝ)) (𝓝 (f (0,x))) :=
      ((a.analytic b).comp (f:=fun s : ℝ => (s,x)) (x:=(0:ℝ))
        (analyticAt_id.prod analyticAt_const)).continuousAt.continuousWithinAt
    have r := t.continuousWithinAt (s:=Set.Ioi (0:ℝ))
    have p := tendsto_nhds_unique j (r.tendsto.congr' (by
      filter_upwards [w] with s h using by simpa only [pow_zero,one_mul] using h.symm))
    exact ⟨0, f, a, fun _ _ => Eventually.of_forall fun _ => by simp, x,b,p.symm ▸ e⟩
  | succ n ih =>
    by_cases d : ∃ y ∈ O, f (0,y) ≠ 0
    · exact ⟨0,f,a,fun _ _ => Eventually.of_forall fun _ => by simp,d⟩
    push Not at d
    obtain ⟨r,v,h⟩ := a.tail
    have g : Tendsto (fun s : ℝ => (s,x)) (𝓝[>] 0) (𝓝 (0,x)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (0:ℝ)) tendsto_id).prodMk_nhds
        tendsto_const_nhds
    obtain ⟨k,l,r₁,r₂,r₃⟩ := ih v (by
      filter_upwards [w,g.eventually (h _ b),self_mem_nhdsWithin] with s u w hs
      change (0:ℝ) < s at hs
      apply mul_left_cancel₀ hs.ne'
      rw [w,d _ b,zero_add,pow_succ] at u
      change s * _ = _ at u
      rw [u]
      ring)
    exact ⟨k+1,l,r₁,succ_step o h d r₂,r₃⟩

theorem Ready.factor (a : Ready O f) (o : IsOpen O) (v : Visible O f) :
    ∃ k g, Ready O g ∧ Factor O k f g ∧ ∃ y ∈ O, g (0,y) ≠ 0 := by
  obtain ⟨x,b,h⟩ := v
  have k : AnalyticAt ℝ (fun s : ℝ => f (s,x)) 0 :=
    (a.analytic b).comp (f:=fun s : ℝ => (s,x)) (x:=(0:ℝ)) (analyticAt_id.prod analyticAt_const)
  obtain ⟨n,u,j,g,w⟩ := k.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h
  exact a.peel (n:=n) o b j.continuousAt g (by
    simpa only [sub_zero,smul_eq_mul] using w.filter_mono nhdsWithin_le_nhds)

end
end Three.PoleClock
