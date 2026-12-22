import TwinTrackPath

/-! The same track derivative is valid with the observation clock moving. -/
namespace Three.TwinTrack
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow ExitFlight ExitExchange
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {α : Type} {l : Filter α} {u τ : α → ℝ} {k : ℝ}


def value (m : Data) (g k : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  ExitFlight.rate m g v (h (inputs k v b q t)) s

def slope (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (s : ℝ) :=
  -((2*g) • M (tangent m v b q h) (clock (s-4)))

lemma formula (e : 1<s) :
    t⁻¹ • (value m g k v b q h t s - value m g k v 0 q h t s) =
      -((2*g) • M (t⁻¹ • (family m v h (inputs k v b q t) -
        family m v h (inputs k v 0 q t))) (clock (s-4))) := by
  have w := ExitIncrement.difference (family m v h (inputs k v b q t))
    (family m v h (inputs k v 0 q t)) (spot (s-4))
  rw [spot_value (by linarith : -3<s-4)] at w
  rw [M_smul,w,smul_comm (2*g)]
  simp only [value,ExitFlight.rate,TailFlight.vel,family,smul_sub]
  abel

theorem joint (c : TailChart.Branch m v q h) (g k : ℝ) (b : Point)
    (j : Tendsto τ l towards) (d : Tendsto u l (𝓝 s)) (e : 1<s) :
    Tendsto (fun i => (τ i)⁻¹ • (value m g k v b q h (τ i) (u i) -
      value m g k v 0 q h (τ i) (u i))) l (𝓝 (slope m g v b q h s)) := by
  have a := ExitMoment.second_time ((compare c k b).comp j) d e
  apply (a.const_smul (2*g)).neg.congr'
  filter_upwards [d.eventually (lt_mem_nhds e)] with i w
  exact (formula w).symm

end
end Three.TwinTrack
