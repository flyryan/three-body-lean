import TwinTrackMoment

/-! Compute the common slope on the zero-coupling line, including radial impacts. -/
namespace Three.TwinTrack
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow ExitFlight ExitExchange
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {α : Type} {l : Filter α} {u τ : α → ℝ} {k : ℝ}


lemma shifted (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) (e : 1<s)
    (w : Ahead v (ExitLine.line s v q)) :
    ∀ᶠ t in towards, value m g 0 v b q h t s =
      U m v g (ExitLine.line s v q+t • b) := by
  have l := vanishes.smul (tendsto_const_nhds (x:=b))
  rw [zero_smul] at l
  have a := l.const_add (ExitLine.line s v q)
  rw [add_zero] at a
  filter_upwards [(path 0 v b q).eventually c.solutions,
    a.eventually (OpenRegular.stable w)] with t z y
  have r : Sol m 0 v (q+t • b) (h (inputs 0 v b q t)) := by
    change Sol m (0*t) v (q+t • b) (h (inputs 0 v b q t)) at z
    rwa [zero_mul] at z
  have j : ExitLine.line s v q+t • b=ExitLine.line s v (q+t • b) := add_assoc _ _ _
  rw [j] at y ⊢
  exact OpenRay.actual r g e y

theorem identify (c : TailChart.Branch m v q h) (p : Apart v) (g : ℝ) (b : Point)
    (e : 1<s) (w : Ahead v (ExitLine.line s v q)) :
    slope m g v b q h s = DU m v g (ExitLine.line s v q) b := by
  have r := joint c g 0 b (show Tendsto (fun t=>t) towards towards from tendsto_id) (tendsto_const_nhds (x:=s)) e
  let f := fun t : ℝ => ExitLine.line s v q+t • b
  have z : f 0=ExitLine.line s v q := by simp [f]
  have a : HasDerivAt f b 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add (ExitLine.line s v q)
  have k : Ahead v (f 0) := by rwa [z]
  have h₀ := (OpenImpulse.derivative p k a m g).tendsto_slope_zero_right
  rw [z] at h₀
  apply tendsto_nhds_unique r
  apply h₀.congr'
  filter_upwards [shifted c g b e w,shifted c g 0 e w] with t i j
  simp only [zero_add,i,j,smul_zero,add_zero,f]

theorem rate (c : TailChart.Branch m v q h) (p : Apart v) (g : ℝ) (b : Point)
    (j : Tendsto τ l towards) (d : Tendsto u l (𝓝 s))
    (e : 1<s) (w : Ahead v (ExitLine.line s v q)) :
    Tendsto (fun i => (τ i)⁻¹ • (ExitFamily.W m g v b q h (τ i) (u i) -
      ExitFamily.W m g v 0 q h (τ i) (u i))) l (𝓝 (DU m v g (ExitLine.line s v q) b)) := by
  rw [←identify c p g b e w]
  exact joint c g g b j d e

end
end Three.TwinTrack
