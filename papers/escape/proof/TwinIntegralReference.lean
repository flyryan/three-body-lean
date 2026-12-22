import TwinChangeFinal

/-! Use the same analytic branch at zero and at the prescribed intercept. -/
namespace Three.TwinIntegral
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow MixedRead MixedSample ExitFamily
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {T : Point →ₗ[ℝ] Point} {B : MixedRead.Test v}


def symmetric (T : Point →ₗ[ℝ] Point) (m : Data) (g : ℝ)
    (v q : Point) (h : Params → Track) :=
  ∀ᶠ s in atTop, ∀ᶠ t in towards,
    T (X m g v 0 q h t s) = X m g v 0 q h t s ∧
    T (Y m g v 0 q h t s) = Y m g v 0 q h t s

lemma auxiliary_witness (c : TailChart.Branch m v q h) (p : Apart v)
    (y₀ : symmetric T m g v q h) :
    ∀ᶠ s in atTop, ∀ᶠ t in towards, MixedGraph.mirror T v q (U m v g) s t
      (X m g v 0 q h t s) (OpenResponse.divided m g v 0 q h t s) := by
  filter_upwards [y₀,OpenResponse.limit p c g 0,eventually_gt_atTop (1:ℝ)] with s l r e
  have w := (ExitParameters.change_an c g 0 e).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [l,OpenBox.large w,OpenBox.large r,self_mem_nhdsWithin] with t y i j z
  refine ⟨y.1,?_,?_,j⟩
  · rw [OpenEquation.rate_exact (show 0<t from z).ne']
    exact y.2
  rw [X_eq,add_sub_cancel_left]
  exact i

theorem witness (c : TailChart.Branch m v q h) (p : Apart v)
    (u : OpenEquation.samples J n m g d v b q h)
    (z₀ : symmetric T m g v q h) (B : MixedRead.Test v) :
    realizes J n m g d v q b B T (fun s => B.linear (TwinChange.value m g v b q h s)) := by
  filter_upwards [OpenEquation.witness p c u,auxiliary_witness c p z₀,
    TwinChange.small_rate c p g b,TwinChange.read c p g b,
    eventually_gt_atTop (1:ℝ)] with s u₁ u₂ u₃ a e
  refine ⟨fun t => X m g v b q h t s,fun t => OpenResponse.divided m g v b q h t s,
    fun t => X m g v 0 q h t s,fun t => OpenResponse.divided m g v 0 q h t s,?_,?_⟩
  · filter_upwards [u₁,u₂,TwinState.small_place c g b e,u₃] with t i j k l
    exact ⟨i,j,k,l⟩
  apply (B.linear.continuous_of_finiteDimensional.continuousAt.tendsto.comp a).congr'
  filter_upwards with t
  simp only [Function.comp_apply,TwinChange.quotient,map_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]

end
end Three.TwinIntegral
