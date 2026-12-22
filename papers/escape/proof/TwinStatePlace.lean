import TwinTrackFinal

/-! The difference of the two first displacements is exactly the intercept at scale zero. -/
namespace Three.TwinState
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow ExitFamily ExitExchange ExitParameters
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {α : Type} {l : Filter α} {u τ : α → ℝ}


lemma same (c : TailChart.Branch m v q h) (g s : ℝ) (b : Point) :
    Z m g v b q h 0 s - Z m g v 0 q h 0 s = b := by
  rw [Z,Z,start c,start c]
  simp only [ExitFlight.change,TailFlight.pos]
  abel

lemma delta :
    X m g v b q h t s - X m g v 0 q h t s =
      t • (Z m g v b q h t s - Z m g v 0 q h t s) := by
  rw [X_eq,X_eq,add_sub_add_left_eq_sub,smul_sub]

theorem position (c : TailChart.Branch m v q h) (g : ℝ) (b : Point)
    (j : Tendsto τ l towards) (d : Tendsto u l (𝓝 s)) (e : 1<s) :
    Tendsto (fun i => (τ i)⁻¹ • (X m g v b q h (τ i) (u i) -
      X m g v 0 q h (τ i) (u i))) l (𝓝 b) := by
  have a := vanishes.comp j
  have z := (shift c g b a d e).sub (shift c g 0 a d e)
  rw [same c] at z
  apply z.congr'
  filter_upwards [j.eventually self_mem_nhdsWithin] with i p
  rw [delta,inv_smul_smul₀ (show 0<τ i from p).ne']
  rfl

lemma small_place (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) (e : 1<s) :
    ∀ᶠ t in towards, smallBox t (t⁻¹ • (X m g v b q h t s-X m g v 0 q h t s) - b) := by
  have y := ((change_an c g b e).sub (change_an c g 0 e)).differentiableAt.hasDerivAt
    |>.tendsto_slope_zero_right
  simp only [zero_add,Pi.sub_apply,same c] at y
  filter_upwards [OpenBox.large y,self_mem_nhdsWithin] with t k i
  have n₀ := (show 0<t from i).ne'
  rw [delta,inv_smul_smul₀ n₀]
  rwa [smul_inv_smul₀ n₀] at k

end
end Three.TwinState
