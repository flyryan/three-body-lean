import TwinStatePlace

/-! Follow both coordinates in the divided equation through the joint limit. -/
namespace Three.TwinState
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow ExitFamily ExitExchange ExitParameters
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {α : Type} {l : Filter α} {u τ : α → ℝ}


def base (m : Data) (v q : Point) (g s : ℝ) : State :=
  (ExitLine.line s v q,U m v g (ExitLine.line s v q))

def variation (m : Data) (v q b : Point) (g s : ℝ) : State :=
  (b,DU m v g (ExitLine.line s v q) b)

lemma limit (c : TailChart.Branch m v q h) (g : ℝ) (b : Point)
    (j : Tendsto τ l towards) (d : Tendsto u l (𝓝 s))
    (e : 1<s) (w : Ahead v (ExitLine.line s v q)) :
    Tendsto (fun i => ExitIncrement.pair m g v b q h (τ i) (u i)) l
      (𝓝 (base m v q g s)) := by
  have r := vanishes.comp j
  have z := (ExitParameters.position c g b r d e).prodMk_nhds
    (ExitParameters.velocity c g b r d e)
  have k : Sol m 0 v q (h (0,v,q)) := c.solutions.self_of_nhds
  have y : W m g v b q h 0 s = U m v g (ExitLine.line s v q) := by
    rw [W,family,ExitFlight.at_zero]
    exact OpenRay.actual k g e w
  rw [X_zero,y] at z
  exact z

theorem joint (c : TailChart.Branch m v q h) (p : Apart v) (g : ℝ) (b : Point)
    (j : Tendsto τ l towards) (d : Tendsto u l (𝓝 s))
    (e : 1<s) (w : Ahead v (ExitLine.line s v q)) :
    Tendsto (fun i => (τ i)⁻¹ • (ExitIncrement.pair m g v b q h (τ i) (u i) -
      ExitIncrement.pair m g v 0 q h (τ i) (u i))) l (𝓝 (variation m v q b g s)) :=
  (position c g b j d e).prodMk_nhds (TwinTrack.rate c p g b j d e w)

end
end Three.TwinState
