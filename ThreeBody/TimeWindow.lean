module

public import ThreeBody.PhysicalLaunch

/-! # A compact time window for a negative energy sublevel

One comparison flight of duration one works for *all* endpoints whose
inertia is at least i.  W is its action.  This allows the endpoint to vary
when taking a minimum over positive flight times.
-/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody
namespace Window

def cap (W a : ℝ) := 1 + W / a
def early (W a i : ℝ) := i / (4 * cap W a * W)
def late (W a : ℝ) := 2 * cap W a ^ 3

theorem positive {W a i : ℝ} (hw : 0 < W) (ha : 0 < a) (hi : 0 < i) :
    0 < early W a i := by unfold early cap; positivity

/-- This uses only the lower of the two action comparison estimates. -/
theorem enclose {W a i I T e u : ℝ} (hw : 0 < W) (ha : 0 < a)
    (hi : 0 < i) (hl : i ≤ I) (ht : 0 < T) (hu : 0 < u)
    (hscale : T = u^3*(2*1))
    (h : I/(2*T) - 4*u*W/3 ≤ e*T) (he : e ≤ -a) :
    T ∈ Ioo (early W a i) (late W a) := by
  have hh := h.trans (mul_le_mul_of_nonneg_right he ht.le)
  have hp : 0 < I/(2*T) := div_pos (hi.trans_le hl) (by positivity)
  have hs : 2*u^3*a < 4*u*W/3 := by
    linarith only [hh,hp,congrArg (fun x => x*a) hscale]
  have hb : u < cap W a := by
    unfold cap
    by_contra! hbig
    have h1 : 1 < u := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hbig
    have h2 : W < u*a := (div_lt_iff₀ ha).mp (by linarith only [hbig])
    have h3 : u^2 < u^3 := by
      simpa [pow_succ] using mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hu)
    linarith only [hs,mul_lt_mul_of_pos_left h2 hu,mul_lt_mul_of_pos_right h3 ha,
      mul_pos hu hw]
  have hcap : 0 < cap W a := hu.trans hb
  constructor
  · have hI : I/(2*T) < 2 * cap W a * W := by
      linarith only [hh,mul_pos ha ht,mul_lt_mul_of_pos_right hb hw,mul_pos hu hw]
    unfold early
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [hl,(div_lt_iff₀ (by positivity)).mp hI]
  unfold late
  linarith only [hscale,pow_lt_pow_left₀ hb hu.le (by decide : 3 ≠ 0)]

end Window

open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}

theorem Flight.negative_window {Q P : Path E} {T i a : ℝ} (H : Flight D T P)
    (G : Flight D 1 Q) (ha : 0 < a) (hi : 0 < i) (hl : i ≤ P.I T)
    (he : P.h D T ≤ -a) :
    T ∈ Ioo (Window.early (Q.valueAt D 1) a i) (Window.late (Q.valueAt D 1) a) := by
  obtain ⟨u,hu,h⟩ := clock_root H.time (show 0 < 2*(1:ℝ) by norm_num)
  exact Window.enclose G.positive_cost ha hi hl H.time hu h
    (H.duration_estimates G hu h).2.1 he

end ThreeBody
