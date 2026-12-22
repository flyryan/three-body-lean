import ExitLowestTransform

/-! The first term ignores both conic directions. -/
namespace Three.ExitLowest
noncomputable section
open Polynomial ExitPartial ExitRank Filter Topology ExitInitial
variable {a b c L Y : Edge → ℝ} {s e t r x : ℝ} {f : MvPolynomial Edge ℝ} {F B : Polynomial Form} {d n : ℕ} {α β : ℝ}


lemma effect_limit (a b c : Edge→ℝ) (s : ℝ) (L : Edge→ℝ) (α β : ℝ) (i : Edge) :
    Tendsto (fun t=>effect a b c s L α β t i) (𝓝[>] (0:ℝ))
      (𝓝 (effect a b c s L α β 0 i)) := by
  have e : Continuous (fun t=>effect a b c s L α β t i) := by
    simp only [effect,orbit,curve]
    fun_prop
  exact e.continuousWithinAt

lemma axis (h : Initial a b c f B d n) (s : ℝ) (L : Edge→ℝ) (α β : ℝ) :
    value (RingHom.id ℝ) s (effect a b c s L α β 0) (B.coeff 0) =
      value (RingHom.id ℝ) s L (B.coeff 0) := by
  have k : Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have add (x y : ℝ) : Tendsto (fun t:ℝ=>x+t*y) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    simpa only [zero_mul,add_zero] using
      (tendsto_const_nhds (x:=x)).add (k.mul (tendsto_const_nhds (x:=y)))
  have l:=(add 1 β).pow d |>.mul (test_limit (u:=fun _=>s) tendsto_const_nhds
    (effect_limit a b c s L α β) k B)
  have o : Tendsto (fun t:ℝ=>t/(1+t*β)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [zero_div] using! k.div (add 1 β) one_ne_zero
  have r:=(add 1 β).pow n |>.mul (test_limit (W:=fun _=>L) (add s α)
    (fun _=>tendsto_const_nhds) o B)
  rw [one_pow,one_mul,test_zero] at l r
  apply tendsto_nhds_unique_of_eventuallyEq l r
  filter_upwards [self_mem_nhdsWithin,(add 1 β).eventually_ne one_ne_zero] with t u v
  exact powers h (ne_of_gt u) v

end
end Three.ExitLowest
