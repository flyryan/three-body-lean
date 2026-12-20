import FastSlideStep

/-! The logarithmic rate vanishes at the boundary, leaving the limiting translation equation. -/
namespace Three.FastSlide
noncomputable section
open Filter Topology Set PoleClock FastMesh FastRow FastTurn
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}
variable {A : PoleClock.Field E} {c u a d : ℝ} {z : ℝ × E}

theorem carry_limit (i : x ∈ A.O) (c : ℝ) :
    Tendsto (fun s => carry A c (s,x)) (𝓝[>] 0) (𝓝 (released c A.K x)) := by
  have f := PoleClock.Field.at_origin x
  have r := (A.ca _ i).tendsto.comp f
  have b := (A.cb _ i).tendsto.comp f
  have l := (show Tendsto (fun s => s) (𝓝[>] (0:ℝ)) (𝓝 0) from
    tendsto_id.mono_left nhdsWithin_le_nhds).pow 2
  have d : Tendsto (fun s => A.flow (s,x)) (𝓝[>] 0) (𝓝 (A.flow (0,x))) :=
    (l.neg.mul r).prodMk_nhds ((tendsto_const_nhds (x:=A.K x)).add (l.smul b))
  have y : A.flow (0,x) = ((0:ℝ),A.K x) := by simp [PoleClock.Field.flow]
  rw [y] at d
  have z := (tendsto_const_nhds (x:=c)).smul d
  rw [Prod.smul_mk,smul_zero] at z
  exact z.prodMk_nhds tendsto_const_nhds

theorem log_limit (i : x ∈ A.O) (c : ℝ) :
    Tendsto (fun s => logRate A c (s,x)) (𝓝[>] 0) (𝓝 0) := by
  have l : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have r := (A.ca _ i).tendsto.comp (PoleClock.Field.at_origin x)
  have y := ((l.const_mul c).mul r).neg
  rw [mul_zero,zero_mul,neg_zero] at y
  exact y

theorem slide_limit {F G : Twin E → ℝ} (h : x ∈ A.O) (w : ℝ)
    (i : AnalyticAt ℝ F ((0,x),t,u)) (j : AnalyticAt ℝ G ((0,x),t,u))
    (b : ∀ᶠ s in 𝓝[>] (0:ℝ),
      FastTurn.bracket F G ((s,x),t,u) (carry A c (s,x)) + w * logRate A c (s,x) *
        F ((s,x),t,u) * G ((s,x),t,u) = 0) :
    FastTurn.bracket F G ((0,x),t,u) (released c A.K x) = 0 := by
  have k : Tendsto (fun s : ℝ => ((s,x),t,u)) (𝓝[>] 0) (𝓝 ((0,x),t,u)) :=
    (PoleClock.Field.at_origin x).prodMk_nhds tendsto_const_nhds
  have m := carry_limit h c
  have l := i.continuousAt.tendsto.comp k
  have r := j.continuousAt.tendsto.comp k
  have cy : ContinuousWithinAt (fun s => carry A c (s,x)) (Ioi 0) 0 := by
    have e : carry A c (0,x) = released c A.K x := by
      simp [carry,released,PoleClock.Field.flow]
    exact show Tendsto (fun s => carry A c (s,x)) _ (𝓝 (carry A c (0,x))) from
      by rw [e];exact m
  have fl (V : Twin E → ℝ) (hV : AnalyticAt ℝ V ((0,x),t,u)) :
      Tendsto (fun s => fderiv ℝ V ((s,x),t,u) (carry A c (s,x))) (𝓝[>] 0)
        (𝓝 (fderiv ℝ V ((0,x),t,u) (released c A.K x))) := by
    have vc : ContinuousWithinAt (fun s => fderiv ℝ V ((s,x),t,u)) (Ioi 0) 0 :=
      hV.fderiv.continuousAt.tendsto.comp k
    have e : released c A.K x = carry A c (0,x) := by
      simp [carry,released,PoleClock.Field.flow]
    rw [e]
    exact vc.clm_apply cy
  have a := fl F i
  have y := fl G j
  have e := ((a.mul r).sub (l.mul y)).add ((((log_limit h c).const_mul w).mul l).mul r)
  have hb := e.congr' (f₂:=fun _ => (0:ℝ)) b
  rw [mul_zero,zero_mul,zero_mul,add_zero] at hb
  exact tendsto_nhds_unique hb tendsto_const_nhds

end
end Three.FastSlide
