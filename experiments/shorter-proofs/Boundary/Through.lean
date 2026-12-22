import ThreeBody.FiniteEnd
import ThreeBody.Energy
open Set Filter
open scoped Topology
namespace ThreeBody

/-- A derivative with a limit at a puncture extends there. The value
assigned to `g t` does not enter the argument. -/
lemma through_point {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : ℝ → X} {t : ℝ} {v : X} (hf : ContinuousAt f t)
    (hg : Tendsto g (𝓝[≠] t) (𝓝 v))
    (hd : ∀ᶠ u in 𝓝[≠] t, HasDerivAt f (g u) u) : HasDerivAt f v t := by
  let s := {u | HasDerivAt f (g u) u}
  have hs : DifferentiableOn ℝ f s :=
    fun _ hu => (HasDerivAt.differentiableAt hu).differentiableWithinAt
  have he : Tendsto (deriv f) (𝓝[≠] t) (𝓝 v) := hg.congr' (hd.mono fun _ h => h.deriv.symm)
  have left := hasDerivWithinAt_Iic_of_tendsto_deriv hs hf.continuousWithinAt
    (nhdsLT_le_nhdsNE t hd) (he.mono_left (nhdsLT_le_nhdsNE t))
  have right := hasDerivWithinAt_Ici_of_tendsto_deriv hs hf.continuousWithinAt
    (nhdsGT_le_nhdsNE t hd) (he.mono_left (nhdsGT_le_nhdsNE t))
  simpa using left.union right

/-- Interval form. Keep the historical completeness argument in the signature. -/
lemma fill_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b t : ℝ} {f g : ℝ → F} (ht : t ∈ Ioo a b)
    (hf : ContinuousOn f (Ioo a b)) (hg : ContinuousOn g (Ioo a b))
    (hd : ∀ u ∈ Ioo a b, u ≠ t → HasDerivAt f (g u) u) :
    HasDerivAt f (g t) t := by
  have h := isOpen_Ioo.mem_nhds ht
  apply through_point (hf.continuousAt h) (hg.continuousAt h).continuousWithinAt.tendsto
  filter_upwards [mem_nhdsWithin_of_mem_nhds h,self_mem_nhdsWithin] with u hu ne
  exact hd u hu ne

end ThreeBody
