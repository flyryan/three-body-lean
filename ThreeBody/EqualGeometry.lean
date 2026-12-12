module

public import ThreeBody.EqualBounds

/-! # Normalized side lengths, area, and the trace of the equal-mass force -/
@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace ThreeBody
open Euler (Path)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Form.tr (P : Form) := P.a + P.c
def Form.det (P : Form) := P.a*P.c - P.b^2

def Euler.Path.zeta (P : Path E) (t : ℝ) := 4 * P.detGram t / (P.I t)^2
def Euler.Path.excess (P : Path E) (t : ℝ) := 2*P.radial t - P.I t*(P.tensor t).tr

namespace Equal

def d₁ (x y : E) := ‖x + Real.sqrt 3 • y‖
def d₂ (x y : E) := ‖x + (-Real.sqrt 3) • y‖
def d₃ (x : E) := 2*‖x‖

lemma dpos {x y : E} (hr : equal.Regular x y) :
    0 < d₁ x y ∧ 0 < d₂ x y ∧ 0 < d₃ x := by
  have h1 := hr 0
  have h2 := hr 1
  have h3 := hr 2
  norm_num [equal,Euler.symmetric] at h1 h2 h3
  exact ⟨by simpa [d₁] using h1,by simpa [d₂] using h2,mul_pos (by norm_num) (norm_pos_iff.mpr h3)⟩

lemma values (x y : E) :
    equal.V x y = 1/d₁ x y + 1/d₂ x y + 1/d₃ x ∧
    (equal.force x y).tr = 4/(d₁ x y)^3 + 4/(d₂ x y)^3 + 4/(d₃ x)^3 := by
  norm_num [equal,Euler.symmetric,Euler.force,Euler.lam,Euler.sep,Euler.V,
    Form.tr,Fin.sum_univ_succ,d₁,d₂,d₃]
  constructor <;> ring

lemma side_sq (x y : E) (a : ℝ) (ha : a^2 = 3) :
    ‖x + a • y‖^2 = ‖x‖^2 + 3*‖y‖^2 + 2*a*⟪x,y⟫ ∧
    ‖x + a • y‖^2 ≤ 4*(‖x‖^2+‖y‖^2) := by
  have h := sq_nonneg ‖y + (-a) • x‖
  rw [sq_dist,neg_sq,ha,real_inner_comm x y] at h
  rw [sq_dist,ha]
  constructor <;> linarith only [h]

lemma moments (x y : E) :
    (d₁ x y)^2 + (d₂ x y)^2 + (d₃ x)^2 = 6*(‖x‖^2+‖y‖^2) ∧
    (d₁ x y)^4 + (d₂ x y)^4 + (d₃ x)^4 =
      18*(‖x‖^2+‖y‖^2)^2 - 24*(‖x‖^2*‖y‖^2 - ⟪x,y⟫^2) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h1 := (side_sq x y _ hs).1
  have h2 := (side_sq x y (-Real.sqrt 3) (by rw [neg_sq,hs])).1
  unfold d₁ d₂ d₃
  constructor
  · rw [h1,h2]
    ring
  · rw [show (4:ℕ) = 2*2 by rfl,pow_mul,pow_mul,pow_mul,h1,h2]
    linear_combination 8*⟪x,y⟫^2*hs

lemma sides {P : Path E} {t : ℝ} (hi : 0 < P.I t) (hd : 0 < P.detGram t)
    (hr : equal.Regular (P.x t) (P.y t)) :
    Sides (d₁ (P.x t) (P.y t)/Real.sqrt (P.I t))
      (d₂ (P.x t) (P.y t)/Real.sqrt (P.I t)) (d₃ (P.x t)/Real.sqrt (P.I t)) (P.zeta t) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp := Real.sqrt_pos.mpr hi
  have hs' := Real.sq_sqrt hi.le
  obtain ⟨h1,h2,h3⟩ := dpos hr
  have hupper {d : ℝ} (h : 0 < d) (hh : d^2 ≤ 4*P.I t) :
      d/Real.sqrt (P.I t) ≤ 2 := by
    rw [div_le_iff₀ hp]
    apply (sq_le_sq₀ h.le (by positivity)).mp
    rw [mul_pow,hs']
    linarith only [hh]
  obtain ⟨hm,hm'⟩ := moments (P.x t) (P.y t)
  refine ⟨div_pos h1 hp,div_pos h2 hp,div_pos h3 hp,
    hupper h1 (side_sq _ _ _ hs).2,
    hupper h2 (side_sq _ _ (-Real.sqrt 3) (by rw [neg_sq,hs])).2,
    hupper h3 ?_,?_,?_,?_,?_⟩
  · unfold d₃ Path.I
    nlinarith only [sq_nonneg ‖P.y t‖]
  · rw [div_pow,div_pow,div_pow,hs',← add_div,← add_div,div_eq_iff hi.ne']
    exact hm
  · have h4 : Real.sqrt (P.I t)^4 = (P.I t)^2 := by
      rw [show (4:ℕ)=2*2 by rfl,pow_mul,hs']
    rw [div_pow,div_pow,div_pow,h4,← add_div,← add_div,Path.zeta]
    field_simp
    unfold Path.I Path.detGram
    linarith only [hm']
  · unfold Path.zeta
    positivity
  · rw [Path.zeta,div_le_iff₀ (sq_pos_of_pos hi)]
    unfold Path.I Path.detGram
    linarith only [sq_nonneg (‖P.x t‖^2 - ‖P.y t‖^2),sq_nonneg ⟪P.x t,P.y t⟫]

lemma normalized {x y : E} {r : ℝ} (_hr : 0 < r) :
    1/(d₁ x y/r) + 1/(d₂ x y/r) + 1/(d₃ x/r) = r*equal.V x y ∧
    4/(d₁ x y/r)^3 + 4/(d₂ x y/r)^3 + 4/(d₃ x/r)^3 = r^3*(equal.force x y).tr := by
  rw [(values x y).1,(values x y).2]
  simp only [div_pow,div_div_eq_mul_div]
  constructor <;> ring

end Equal

namespace Motion
variable {P : Path E} {T : ℝ} (H : Motion equal T P) (U : Unaligned P T)
include H U

lemma shape_bounds {t : ℝ} (ht : t ∈ Ioo 0 T) :
    0 < P.zeta t ∧ P.zeta t ≤ 1 ∧
    (1-P.zeta t) * equal.V (P.x t) (P.y t) ≤
      5*(P.I t * (equal.force (P.x t) (P.y t)).tr - 2*equal.V (P.x t) (P.y t)) ∧
    (P.zeta t ≤ 1/20 → 13/4 * equal.V (P.x t) (P.y t) ≤
      P.I t * (equal.force (P.x t) (P.y t)).tr) := by
  have hi := H.I_pos ht
  have hr := Real.sqrt_pos.mpr hi
  have hs := Equal.sides hi (U t ht) (H.reg t ht)
  obtain ⟨h1,h2⟩ := Equal.normalized (x := P.x t) (y := P.y t) hr
  rw [show Real.sqrt (P.I t)^3 = Real.sqrt (P.I t)*P.I t by
    rw [pow_succ,Real.sq_sqrt hi.le,mul_comm]] at h2
  refine ⟨hs.zpos,hs.zle,?_,fun hz => ?_⟩
  · have hh := Equal.spread hs
    rw [h1,h2] at hh
    apply le_of_mul_le_mul_left _ hr
    linarith only [hh]
  · have hh := Equal.near hs hz
    rw [h1,h2] at hh
    apply le_of_mul_le_mul_left _ hr
    linarith only [hh]

lemma potential_lower {t : ℝ} (ht : t ∈ Ioo 0 T) :
    1/2 ≤ Real.sqrt (P.I t) * equal.V (P.x t) (P.y t) := by
  have hi := H.I_pos ht
  have hs := Equal.sides hi (U t ht) (H.reg t ht)
  rw [← (Equal.normalized (Real.sqrt_pos.mpr hi)).1]
  have hh := one_div_le_one_div_of_le hs.hu hs.u2
  exact hh.trans ((le_add_of_nonneg_right (one_div_pos.mpr hs.hv).le).trans
    (le_add_of_nonneg_right (one_div_pos.mpr hs.hw).le))

end Motion
end ThreeBody
