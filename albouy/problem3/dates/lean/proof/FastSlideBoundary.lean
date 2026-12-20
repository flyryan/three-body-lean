import FastSlideMatched
import FastSlideLimits

/-! The limiting two-observation quotient is stationary on an open part of the limiting field. -/
namespace Three.FastSlide
noncomputable section
open Filter Topology Set PoleClock FastMesh FastRow FastTurn
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}
variable {A : PoleClock.Field E} {c u a d : ℝ} {z : ℝ × E}

variable {h k : ℝ × E → ℝ → ℝ} {p r : ℕ}

def Physical (A : PoleClock.Field E) (c d : ℝ) (J : Set ℝ)
    (f g : ℝ × E → ℝ → ℝ) (x : E) :=
  ∀ᶠ z in 𝓝 ((0:ℝ),x), 0 < z.1 → Drifts A c d z J f g

theorem edge (j : x ∈ A.O) (e : ∀ᶠ w in 𝓝 ((0:ℝ),x), Match f g h k a p r w J)
    (v : Physical A c d J f g x) (o : IsOpen J)
    (m : ∀ l ∈ M, AnalyticOnNhd ℝ l J)
    (gh : Row A.O M g) (hh : Row A.O M h) (kh : Row A.O M k)
    (i : t ∈ J) (l : u ∈ J) :
    FastTurn.bracket (num h k) (den k) ((0,x),t,u) (released c A.K x) = 0 := by
  obtain ⟨i₁,i₂⟩ := both hh kh m j i l
  have b := PoleClock.Field.at_origin x
  have y : Tendsto (fun s : ℝ => ((s,x),t,u)) (𝓝[>] 0) (𝓝 ((0,x),t,u)) :=
    b.prodMk_nhds tendsto_const_nhds
  apply slide_limit j ((↑(p+r):ℝ) - ↑(r+r)) i₁ i₂
  filter_upwards [b.eventually e.eventually_nhds,b.eventually v,self_mem_nhdsWithin,
    b.eventually (((gh.slice a).analytic j).eventually_analyticAt),
    y.eventually i₁.eventually_analyticAt,y.eventually i₂.eventually_analyticAt]
      with s f' g' w' q b' u'
  exact correction f' o i l (g' w') q.differentiableAt b'.differentiableAt
    u'.differentiableAt (show 0 < s from w').ne'

theorem sliding (j : x ∈ A.O) (e : ∀ᶠ w in 𝓝 ((0:ℝ),x), Match f g h k a p r w J)
    (v : Physical A c d J f g x) (o : IsOpen J)
    (m : ∀ l ∈ M, AnalyticOnNhd ℝ l J)
    (gh : Row A.O M g) (hh : Row A.O M h) (kh : Row A.O M k) :
    FastTurn.Sliding c A.K x J h k := by
  have ne : Tendsto (fun y => ((0:ℝ),y)) (𝓝 x) (𝓝 (0,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  unfold Physical at v
  filter_upwards [ne.eventually e.eventually_nhds,ne.eventually v.eventually_nhds,
    A.op.eventually_mem j] with y k' f' s t' p' u' r'
  exact edge s k' f' o m gh hh kh p' r'

end
end Three.FastSlide
