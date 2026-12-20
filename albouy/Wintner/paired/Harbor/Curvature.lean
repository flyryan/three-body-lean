module

public import Harbor.Scaling

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
def turn (z w : ℝ→V ℝ) (t : ℝ) := swing z w (radius z) t ⬝ᵥ swing z w (radius z) t
def bend (z w f : ℝ→V ℝ) (c t : ℝ) :=
  turn z w t - c + radius z t*(z t ⬝ᵥ f t)

lemma turn_eq (w : ℝ→V ℝ) (a : 0<radius z t) :
    turn z w t = radius z t*(w t ⬝ᵥ w t - radial z w t^2) := by
  rw [turn,swing,cross_dot_cross,dotProduct_comm (drift w (radius z) t)
    (ray z (radius z) t)]
  simp only [ray,drift,smul_dotProduct,dotProduct_smul,smul_eq_mul,←radius_sq z t,radial]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt a.le]
  ring

variable (p : Duo c z w g f)
include p
lemma Duo.bending :
    ∀ᶠ t in atTop,HasDerivAt (radial z w) (bend z w f c t / radius z t^2) t := by
  filter_upwards [p.virial,p.rad,p.pos] with t h k u
  convert h.div k u.ne' using 1
  · rfl
  rw [bend,turn_eq w u,energy,radial]
  field_simp
  ring

lemma Duo.bend_limit (s : Tendsto (swing z w (radius z)) atTop (𝓝 0)) :
    Tendsto (bend z w f c) atTop (𝓝 (-c)) := by
  obtain ⟨K,k,h⟩:=p.tide
  have e:=(p.little.pow 3).const_mul (3*K)
  rw [zero_pow (by decide:3≠0),mul_zero] at e
  have err : Tendsto (fun t=>radius z t*(z t ⬝ᵥ f t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) ?_ e
    filter_upwards [h,p.pos] with t b a
    rw [Function.comp_apply,abs_mul,abs_of_pos a]
    have m := (dot_bound (z t) (f t)).trans
      (mul_le_mul_of_nonneg_left b (by positivity : 0≤3*radius z t))
    apply (mul_le_mul_of_nonneg_left m a.le).trans
    change radius z t*(3*radius z t*(K*radius z t/t^3))≤_
    exact le_of_eq (by rw [div_pow];ring)
  unfold bend turn
  simpa only [zero_dotProduct,zero_sub,add_zero] using
    ((limit_dot s s).sub_const c).add err

end Harbor
