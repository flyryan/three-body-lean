import DoubleShear

/-! Transfer a joint identity to both displaced states with the
same small parameter. Only then take the limit in the seventeen tests. -/
namespace Three.DoubleTransfer
noncomputable section
open RealPhase TailChart TailFlight ExitPlane ExitInput ExitUniform
open DoubleClock DoubleCode DoubleScale Outward.Example Filter Topology
variable {v b : Point} {u h : Params → Track} {f : Code}

def curve (v b : Point) (u : Params → Track) (f : Code) :=
  ∀ᶠ t in atTop, point (Real.exp t) (DoubleShear.view v b u (LogShear.sample t 0)) f=0

lemma identify (a : TailChart.Branch m v 0 u) (c : TailChart.Branch m v (off v) h)
    (b : Point) :
    ∀ᶠ s in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), DoubleScale.state v b h s t =
      ExitClock.chart m 1 v b u 1 (address 1 1 s t) := by
  have w := exchange (Z:=packet m 1 1 v b h) (large m 1 1 v b h) (fun s=>small c 1 s b) a.unique
  filter_upwards [w,eventually_gt_atTop (4:ℝ)] with s j e
  filter_upwards [j,(ExitFlight.solution_near c 1 b).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))] with t l sol
  rw [packet,data_eq m v b one_ne_zero e] at l
  have x := ExitClock.read one_ne_zero e sol (l (sol.rescale (spot (s-4)))) 1
  rw [one_smul] at x
  exact x

lemma transfer (p : Scalene v) (a : TailChart.Branch m v 0 u)
    (c : TailChart.Branch m v (off v) h) (l : curve v b u f) :
    ∀ᶠ s in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ),
      point (s/t) (fun d => DoubleScale.state v b h (rate d*s) t) f=0 := by
  have k := DoubleShear.sector a p.apart l
  have y := exchange (Z:=address 1 1) (address_limit 1 1) (address_cont 1 1) k
  filter_upwards [y,eventually_gt_atTop (0:ℝ),eventually_all.mpr
    (fun d => (DoubleAlong.late d).eventually (identify a c b))] with s z e g
  filter_upwards [z,self_mem_nhdsWithin,eventually_all.mpr g] with t w r j
  have x := w (div_pos (show 0<t from r) e)
  have q : (fun d => DoubleScale.state v b h (rate d*s) t) =
      DoubleShear.view v b u (address 1 1 s t) := by
    funext d
    rw [DoubleShear.view,DoubleShear.at_address d e]
    exact j d
  rw [q,←inv_div]
  exact x

theorem free (p : Scalene v) (w : DoubleBands.Bounds v)
    (a : TailChart.Branch m v 0 u) (n : ExitTransverse.cut v b≠0)
    (P : Ideal Code) (l : ∀ f∈P,curve v b u f) :
    ∃ x : Labels → Code, Radial.Free MvPolynomial.C P x := by
  obtain ⟨h,c⟩ := TailChart.solve m (ExitFlight.safe p m one_ne_zero)
  obtain ⟨A,M,N,j⟩ := seventeen p w c n
  obtain ⟨x,r⟩ := encode v A M N
  refine ⟨x,fun f e => j f ?_⟩
  filter_upwards [transfer p a c (l _ e),eventually_all.mpr
    (fun d => (DoubleAlong.late d).eventually (eventually_gt_atTop 1))] with s z g
  filter_upwards [z,eventually_all.mpr (fun d => ExitFive.stable p c
    (ExitDirection.regular_line p m one_ne_zero (rate d*s)) 1 b (g d))] with t y k
  rw [r _ (fun d => DoubleScale.state v b h (rate d*s) t) k] at y
  exact y

end
end Three.DoubleTransfer
