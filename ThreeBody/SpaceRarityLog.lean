module

public import ThreeBody.SpaceRaritySmooth

/-! # Differentiation along the logarithmic parameter -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Filter
open scoped Topology

/-- Derivative with respect to log t. We work at positive t throughout. -/
def Dot (f : ℝ → ℝ) (a t : ℝ) := HasDerivAt f (a/t) t

namespace Dot
variable {f g : ℝ → ℝ} {a b c t : ℝ}

lemma ordinary (d : Dot f a t) : HasDerivAt f (a/t) t := d

lemma diff (d : Dot f a t) : DifferentiableAt ℝ f t := d.ordinary.differentiableAt

lemma of_diff (hf : DifferentiableAt ℝ f t) (ht : 0<t) : ∃ a, Dot f a t :=
  ⟨deriv f t*t,by unfold Dot; rw [mul_div_cancel_right₀ _ ht.ne']; exact hf.hasDerivAt⟩

lemma const (t c : ℝ) : Dot (fun _ => c) 0 t := by
  unfold Dot
  rw [zero_div]
  exact hasDerivAt_const _ _

lemma arg (ht : 0<t) : Dot (fun x => x) t t := by
  unfold Dot
  rw [div_self ht.ne']
  exact hasDerivAt_id' t

lemma same (df : Dot f a t) (dg : Dot g b t) (ht : 0<t)
    (h : f =ᶠ[𝓝 t] g) : a=b := by
  have he := df.ordinary.unique (dg.ordinary.congr_of_eventuallyEq h)
  apply mul_right_cancel₀ (inv_ne_zero ht.ne')
  simpa only [div_eq_mul_inv] using he

lemma coeff (df : Dot f a t) (h : a=b) : Dot f b t := h ▸ df

lemma plus (df : Dot f a t) (dg : Dot g b t) :
    Dot (fun x => f x+g x) (a+b) t := by
  unfold Dot
  rw [add_div]
  exact df.ordinary.add dg.ordinary

lemma minus (df : Dot f a t) (dg : Dot g b t) :
    Dot (fun x => f x-g x) (a-b) t := by
  unfold Dot
  rw [sub_div]
  exact df.ordinary.sub dg.ordinary

lemma neg (df : Dot f a t) : Dot (fun x => -f x) (-a) t := by
  unfold Dot
  rw [neg_div]
  exact df.ordinary.neg

lemma times (df : Dot f a t) (dg : Dot g b t) :
    Dot (fun x => f x*g x) (f t*b+a*g t) t := by
  unfold Dot
  convert df.ordinary.mul dg.ordinary using 1
  ring

lemma scale (df : Dot f a t) (c : ℝ) :
    Dot (fun x => c*f x) (c*a) t := by
  exact ((const t c).times df).coeff (by ring)

lemma offset (df : Dot f a t) (c : ℝ) :
    Dot (fun x => f x-c) a t := (df.minus (const t c)).coeff (sub_zero _)

lemma square (df : Dot f a t) : Dot (fun x => f x^2) (2*f t*a) t := by
  simp only [sq]
  exact (df.times df).coeff (by ring)

end Dot
end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
