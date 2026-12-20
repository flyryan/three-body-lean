module

public import Harbor.Bound

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable (p : Duo c z w g f)
include p

lemma Duo.nonpos (h : Tendsto (energy w (radius z) c) atTop (𝓝 b)) :
    b ≤ 0 := by
  by_contra! h₀
  have k:=(h.add p.error)
  rw [add_zero] at k
  have a : ∀ᶠ t in atTop, b/2 ≤ energy w (radius z) c t + c/radius z t + z t ⬝ᵥ f t := by
    filter_upwards [k.eventually (le_mem_nhds (half_lt_self h₀)),p.pos] with t e g
    linarith [div_pos p.mass g]
  obtain ⟨C,r⟩:=integrate_low p.virial a
  have m := (fall C).const_add (b/2)
  rw [add_zero] at m
  have q : b/2≤0 := by
    apply le_of_tendsto_of_tendsto m p.mixed
    filter_upwards [r,eventually_gt_atTop (0:ℝ)] with t ht e
    field_simp
    linarith
  linarith

lemma Duo.ceiling :
    ∀ᶠ t in atTop, energy w (radius z) c t ≤ 1/t := by
  obtain ⟨e,h,a⟩:=p.energy_limit
  have b:=p.nonpos h
  filter_upwards [a.eventually (ge_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)] with t l k
  rw [le_div_iff₀ k]
  linarith [mul_nonpos_of_nonneg_of_nonpos k.le b]

lemma Duo.speed :
    ∀ᶠ t in atTop, radius z t*len (w t)^2 ≤ 2*c+1 := by
  filter_upwards [p.ceiling,p.positive] with t h u
  obtain ⟨a,b,j⟩:=u
  have b' : 0<t := by linarith
  unfold energy at h
  rw [len_sq]
  have g := mul_le_mul_of_nonneg_left h a.le
  rw [mul_sub,mul_div_cancel₀ _ a.ne',mul_one_div] at g
  linarith [(div_le_one b').mpr j]

end Harbor
