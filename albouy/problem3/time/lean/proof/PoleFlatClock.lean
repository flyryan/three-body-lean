import PoleFlatRate

/-! No rational clock exists on the joint level in any prescribed compatible plane. -/
namespace Three.PoleFlat
noncomputable section
open Filter Topology PoleClock PoleEllipse PoleChart
open RealPhase PoleChart.Site
variable {p : Site} {w : Space} {d : ℕ} {f g : Phase} {F G : Space → ℝ} {l : V ℝ}


theorem impossible (t : PlaneGap.compatible l p.L)
    (v : g ∉ equationsOf (PlaneGap.slice p.m p.h p.L l))
    (h : step p.m f g ∈ equationsOf (PlaneGap.slice p.m p.h p.L l)) : False := by
  obtain ⟨d,F,G,a,b,u⟩ := p.divide f g
  have y := visible (p:=p) (d:=d) t b (fun z k => (u z k).2) v
  let R := pass (shift l)
  let A := (cut (p:=p) t).field
  apply PoleClock.Field.impossible (A:=A) (T:=(fun w => F w/G w) ∘ R)
    (reflect _ a) (reflect _ b) y
  intro z k
  change shift l z ∈ p.O at k
  have q : Tendsto R (𝓝 ((0:ℝ),z)) (𝓝 ((0:ℝ),shift l z)) := R.continuous.continuousAt
  filter_upwards [q.eventually (near (p:=p) k),
    q.eventually (a.analytic k).eventually_analyticAt,
    q.eventually (b.analytic k).eventually_analyticAt] with w c s r i j
  change G (R w) ≠ 0 at j
  have e : DifferentiableAt ℝ (fun x => F x/G x) (R w) :=
    (s.div r j).differentiableAt
  refine ⟨(mul_div_cancel₀ _ j).symm,e.comp w R.differentiableAt,?_⟩
  rw [(cut (p:=p) t).tangent e]
  exact rate (w:=R w) (image t.1 _) t.2 (c i) u e j h

/-- No rational Newtonian clock on any compatible planar joint level. -/
theorem no_clock (m : Data) (h : ℝ) {L : V ℝ}
    (a : PlaneGap.compatible l L) : PoleTime.NoClock m (PlaneGap.slice m h L l) := by
  intro f g e
  by_contra q
  exact impossible (p:=⟨m,h,L⟩) (f:=f) (g:=g) a q e

end
end Three.PoleFlat
