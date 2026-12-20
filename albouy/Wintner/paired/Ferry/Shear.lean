module

public import Ferry.Moment

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
lemma zero_impulse (p : Duo c z w g f) (s : Parabolic c z w)
    (k : Tendsto (momentum z w) atTop (𝓝 0)) :
    Tendsto (impulse z w c) atTop (𝓝 0) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro l h
  obtain ⟨U,y⟩:=(capped_swing p s k).limit h
  have b:=((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mono_left h).smul
    ((tendsto_const_nhds (x:=c)).smul y)
  rw [zero_smul] at b
  refine b.congr' (Eventually.of_forall fun t=>?_)
  simp only [impulse,unit_turn,Function.comp_apply,smul_smul,zoom]
  congr 1
  ring

lemma normalized (z : ℝ→V ℝ) (s : 0<radius z t) :
    ray z (radius z) t ⬝ᵥ ray z (radius z) t=1 := by
  rw [ray,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←radius_sq z t]
  field_simp

lemma unit_axis {l : Filter ℝ} [l.NeBot] (o : l ≤ atTop)
    (d : ∀ᶠ t in atTop,0<radius z t)
    (p : Tendsto (ray z (radius z)) l (𝓝 Z)) : Z ⬝ᵥ Z=1 :=
  tendsto_nhds_unique_of_eventuallyEq (limit_dot p p) tendsto_const_nhds
    ((d.filter_mono o).mono fun _ a=>normalized z a)

lemma coasting {l : Filter ℝ} [l.NeBot] (o : l ≤ atTop)
    (p : Duo c z w g f) (s : Parabolic c z w)
    (hz : Tendsto (ray z (radius z)) l (𝓝 Z))
    (hw : Tendsto (drift w (radius z)) l (𝓝 U)) :
    U=√(2*c) • Z := by
  have h:=unit_axis o p.pos hz
  have e : Z≠0 := by intro t;rw [t,zero_dotProduct] at h;exact zero_ne_one h
  have a : Z ⨯₃ U=0 := tendsto_nhds_unique (limit_cross hz hw)
    (s.radial_motion.mono_left o)
  obtain ⟨k,rfl⟩:=parallel e a
  have r : Z ⬝ᵥ k • Z = √(2*c) := by
    refine tendsto_nhds_unique_of_eventuallyEq (limit_dot hz hw) ((growth s).mono_left o) ?_
    filter_upwards [p.pos.filter_mono o] with t u
    rw [ray,drift,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,velocity,radial]
    field_simp
  rw [dotProduct_smul,h,smul_eq_mul,mul_one] at r
  rw [r]

end Ferry
