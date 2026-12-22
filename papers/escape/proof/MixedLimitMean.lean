import MixedLimitStrip

/-! A time between the endpoints after freezing two moving spatial arguments. -/
namespace Three.MixedLimit
noncomputable section
open RealPhase Filter Topology Set OpenBox
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y : E} {a b : ℝ → E} {f : ℝ × E → ℝ} {t r : ℝ}


def sample (f : ℝ × E → ℝ) (a b : ℝ → E) (t r : ℝ) : Prop :=
  r ∈ Ioo 0 t ∧ time f (r,a t) - time f (r,b t) = (f (t,a t)-f (t,b t)) / t

lemma choose_sample (h : AnalyticAt ℝ f (0,x)) (z : ∀ᶠ p in 𝓝 x, f (0,p)=0)
    (u : Tendsto a towards (𝓝 x)) (v : Tendsto b towards (𝓝 x)) :
    ∃ r : ℝ → ℝ, Tendsto r towards (𝓝 0) ∧ ∀ᶠ t in towards, sample f a b t (r t) := by
  have l : ∀ᶠ t in towards, ∃ r, sample f a b t r := by
    filter_upwards [strip h u,strip h v,u.eventually z,v.eventually z,
      self_mem_nhdsWithin] with t e d i j p
    change 0<t at p
    let F := fun r : ℝ => f (r,a t)-f (r,b t)
    let D := fun r : ℝ => time f (r,a t) - time f (r,b t)
    have g (r : ℝ) (k : r∈Icc 0 t) : HasDerivAt F (D r) r :=
      (partial_time (e r k)).sub (partial_time (d r k))
    obtain ⟨r,y,w⟩ := exists_hasDerivAt_eq_slope F D p
      (fun r k => (g r k).continuousAt.continuousWithinAt)
      (fun r k => g r ⟨k.1.le,k.2.le⟩)
    refine ⟨r,y,?_⟩
    simpa only [F,D,i,j,sub_zero] using w
  classical
  let r := fun t => if u : ∃ r, sample f a b t r then u.choose else 0
  have k : ∀ᶠ t in towards, sample f a b t (r t) := by
    filter_upwards [l] with t e
    dsimp only [r]
    rw [dite_eq_left e]
    exact e.choose_spec
  exact ⟨r,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds vanishes
    (k.mono fun _ j => j.1.1.le) (k.mono fun _ j => j.1.2.le),k⟩

end
end Three.MixedLimit
