import ExitExchangeEstimate

/-! Differentiate an ordinary pointwise limit via a two-variable limit of derivatives. -/
namespace Three.ExitExchange
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight 
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t s x ε : ℝ} {F D : ℝ → ℝ → E} {C : ℝ → E} {d : E}


abbrev around (s : ℝ) : Filter (ℝ × ℝ) := (𝓝[>] (0:ℝ)) ×ˢ (𝓝 s)

theorem swap
    (c : ∀ᶠ x in 𝓝 s, Tendsto (fun t=>F t x) (𝓝[>] (0:ℝ)) (𝓝 (C x)))
    (h : ∀ᶠ p in around s, HasDerivAt (F p.1) (D p.1 p.2) p.2)
    (u : Tendsto (fun p=>D p.1 p.2) (around s) (𝓝 d)) :
    HasDerivAt C d s := by
  apply HasDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε ep
  have b:= ((u.sub_const d).norm)
  rw [sub_self,norm_zero] at b
  obtain ⟨P,a,Q,z,r⟩:=eventually_prod_iff.mp (h.and (b.eventually (gt_mem_nhds ep)))
  obtain ⟨R,t,l⟩:=Metric.eventually_nhds_iff.mp z
  filter_upwards [c,Metric.ball_mem_nhds s t] with x e v
  refine estimate (D:=D) (convex_ball s R) (Metric.mem_ball_self t) v c.self_of_nhds e ?_
  filter_upwards [a] with t g
  intro y i
  have j:=r g (l i)
  exact ⟨j.1,le_of_lt j.2⟩

theorem tail {G : ℝ → E}
    (c : ∀ᶠ x in atTop, Tendsto (fun t=>F t x) (𝓝[>] (0:ℝ)) (𝓝 (C x)))
    (h : ∀ᶠ s in atTop, ∀ᶠ p in around s, HasDerivAt (F p.1) (D p.1 p.2) p.2)
    (u : ∀ᶠ s in atTop, Tendsto (fun p=>D p.1 p.2) (around s) (𝓝 (G s))) :
    ∀ᶠ s in atTop, HasDerivAt C (G s) s := by
  obtain ⟨a,l⟩:=eventually_atTop.mp c
  filter_upwards [eventually_gt_atTop a,h,u] with s b j w
  apply swap _ j w
  exact (lt_mem_nhds b).mono fun _ e=>l _ (le_of_lt e)

end
end Three.ExitExchange
