module

public import ThreeBody.SpaceNewtonSecFrame

/-! # Rigorous initial secant bounds from the current pair of endpoint errors. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

variable (hg : Paid C b₁ g r₁) (hc : Checked C m b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (HF : Dynamics M F) (HG : Dynamics M G)
  (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hb : Together C.size m b₁ x y F G)

def off (R : ℕ) (b : Anchor) (g : Sheet) (x : ℝ) (F : ℝ → Triple3) :=
  positionError F (g.run R x) (b.time R x) (timeValue R g.span x)
def rate (R : ℕ) (b : Anchor) (g : Sheet) (x : ℝ) (F : ℝ → Triple3) :=
  velocityError F (g.speed R x) (b.time R x) (timeValue R g.span x)
def kick (M : Masses) (R : ℕ) (b : Anchor) (g : Sheet) (x : ℝ) (F : ℝ → Triple3) :=
  forceError M F (g.bend R x) (b.time R x) (timeValue R g.span x)

lemma off_open (R : ℕ) (b : Anchor) (g : Sheet) (x : ℝ) (F : ℝ → Triple3) :
    off R b g x F 0 = offset R b F x + (b.point R x - g.run R x 0) := by
  unfold off positionError offset
  rw [mul_zero,add_zero,sub_add_sub_cancel]

lemma rate_open (R : ℕ) (b : Anchor) (g : Sheet) (x : ℝ) (F : ℝ → Triple3) :
    rate R b g x F 0 = timeValue R g.span x • drift R b F x +
      (timeValue R g.span x • b.rate x - g.speed R x 0) := by
  unfold rate velocityError drift
  rw [mul_zero,add_zero,smul_sub,sub_add_sub_cancel]

include hg hc hx hy hb

lemma open_q (hd : x ≠ y) :
    ‖off C.size b₁ g x F 0 - off C.size b₁ g y G 0‖ <
      ((fee C m b₁ g r₁).a:ℝ)*|x-y| := by
  rw [off_open,off_open,add_sub_add_comm]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans
    (add_le_add hb.pos.rise (pos_join hc.joint hx hy C.size))) ?_
  simp only [fee,initialQ,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_one,Rat.cast_ofNat]
  have h := mult_pos m
  have hp := hb.pos.pos
  have hr : 0 < (C.size:ℝ) := by exact_mod_cast hg.fence.size
  rw [← add_mul]
  apply mul_lt_mul_of_pos_right _ (abs_pos.mpr (sub_ne_zero.mpr hd))
  let d := (radius (deltaLines b₁.place (atStart g.position)):ℝ)/C.size
  have hd' : 0 ≤ d := by unfold d; positivity
  change _ + 512*d < _*(_+d+_)
  linarith only [hp,hd',mul_nonneg h.le hd',div_pos (by norm_num : (0:ℝ) < 1) hr,
    mul_pos h (div_pos (by norm_num : (0:ℝ) < 1) hr)]

lemma open_v :
    ‖rate C.size b₁ g x F 0 - rate C.size b₁ g y G 0‖ ≤
      ((fee C m b₁ g r₁).b:ℝ)*|x-y| := by
  have hh := delta_h hg.fence hc.smooth hx hy
  have hm := (hh.weaken (abs_nonneg _) le_rfl
    ((hg.fence.clock hx).1.trans (hg.fence.clock hx).2)).smul hb.vel
  rw [rate_open,rate_open,add_sub_add_comm]
  refine ((norm_add_le _ _).trans
    (add_le_add hm.rise (vel_join hc.joint hg.den hx hy C.size))).trans ?_
  simp only [fee,initialV,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_intCast,Rat.cast_ofNat]
  have h := mult_pos m
  have hp := hb.vel.pos
  have hr : 0 < (C.size:ℝ) := by exact_mod_cast hg.fence.size
  have hk : 0 < (lo b₁.den:ℝ) := by exact_mod_cast hg.den
  have hu := hh.pos
  let d := (radius (misfit b₁ g):ℝ)/((C.size:ℝ)*lo b₁.den)
  have hd' : 0 ≤ d := by unfold d;positivity
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  change _ + 513*d ≤ _*(_+d)
  linarith only [hd',mul_nonneg h.le hd',mul_nonneg hu hp]

end Ribbon.Sec

end Newton

end ThreeBody.Space
