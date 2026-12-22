import PlaneRatioLinear

/-! Continuity forces a five-dimensional section of any intermediate value. -/
namespace Three.PlaneRatio
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame PlaneGap PlaneRead Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {A : Axes n} {w x y : Coord} {r : Snapshot} {S : Set Snapshot} {f g : Phase}


lemma convex (i : Fin 6) (c z : Short) :
    Convex ℝ {w : Coord | drop i c w = z} := by
  intro x hx y hy a b _ _ k
  change drop i c x = z at hx
  change drop i c y = z at hy
  change drop i c (a • x + b • y) = z
  have d : drop i c (a • x + b • y) = a • drop i c x + b • drop i c y := by
    funext j
    simp only [drop,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [d,hx,hy,Convex.combo_self k]

variable {U : Set Coord} {F : Coord → ℝ} {t : ℝ}

lemma section_at (o : IsOpen U) (u : Convex ℝ U) (b : ∀ x ∈ U, ContinuousAt F x)
    (p : x ∈ U) (q : y ∈ U) (l : F x < t) (r : t < F y)
    (i : Fin 6) (c : Short) (z : drop i c x = drop i c y) :
    ∀ᶠ v in 𝓝 (drop i c x), ∃ w ∈ U, F w = t ∧ drop i c w = v := by
  let B (w : Coord) (v : Short) := w + raise i (v - drop i c x)
  have at0 (w : Coord) : B w (drop i c x) = w := by
    unfold B; rw [sub_self,rz,add_zero]
  have cb (w : Coord) : Continuous (B w) :=
    continuous_const.add ((continuous_raise i).comp (continuous_id.sub continuous_const))
  have e (w : Coord) (j : w ∈ U) : ∀ᶠ v in 𝓝 (drop i c x), B w v ∈ U :=
    (cb w).continuousAt (o.mem_nhds (by rw [at0];exact j))
  have d (w : Coord) (j : w ∈ U) : ContinuousAt (fun v => F (B w v)) (drop i c x) :=
    (show ContinuousAt F (B w (drop i c x)) by rw [at0];exact b w j).comp (cb w).continuousAt
  have f := (d x p).eventually_lt (continuousAt_const (y:=t)) (by rw [at0];exact l)
  have g := (continuousAt_const (y:=t)).eventually_lt (d y q) (by rw [at0];exact r)
  filter_upwards [e x p,e y q,f,g] with v j k a b'
  have w : IsPreconnected (U ∩ {w | drop i c w = v}) := (u.inter (convex i c v)).isPreconnected
  have L : drop i c (B x v) = v := by unfold B; rw [translate,add_sub_cancel]
  have R : drop i c (B y v) = v := by unfold B; rw [translate,←z,add_sub_cancel]
  obtain ⟨s,⟨h₁,h₂⟩,h₃⟩ := w.intermediate_value (a:=B x v) (b:=B y v)
    ⟨j,L⟩ ⟨k,R⟩ (f:=F) (fun w k => (b w k.1).continuousWithinAt) (show t ∈ Set.Icc _ _ from ⟨a.le,b'.le⟩)
  exact ⟨s,h₁,h₃,h₂⟩

end
end Three.PlaneRatio
