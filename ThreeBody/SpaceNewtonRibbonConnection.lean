module

public import ThreeBody.SpaceNewtonRibbonResponse

/-! # Match consecutive parameterized pieces without any numerical division of polynomials -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}

/-- Unnormalised endpoint polynomials. Positions and clock are divided by
the common scale, velocities by the positive polynomial `den`. -/
structure Anchor where
  clock : Coeff
  place : Lines
  velocity : Lines
  den : Coeff
  eq : ℚ
  ev : ℚ

def Anchor.after (b : Anchor) (g : Sheet) (dq dv : ℚ) : Anchor :=
  ⟨plus b.clock g.span,atEnd g.position,atEnd (nextTime g.position),g.span,dq,dv⟩

noncomputable def Anchor.time (R : ℕ) (b : Anchor) := timeValue R b.clock
noncomputable def Anchor.point (R : ℕ) (b : Anchor) := curve R b.place
noncomputable def Anchor.rate (b : Anchor) (x : ℝ) :=
  (Local.ev b.den x)⁻¹ • lines b.velocity x

structure At (R : ℕ) (b : Anchor) (x : ℝ) (F : ℝ → Triple3) : Prop where
  place : ‖F (b.time R x) - b.point R x‖ ≤ (b.eq:ℝ)
  rate : ‖deriv F (b.time R x) - b.rate x‖ ≤ (b.ev:ℝ)

def deltaLines (l m : Lines) : Lines := zip3 subV l m
def prodLines (z : Coeff) (l : Lines) : Lines := map3 (mulV z) l
def misfit (b : Anchor) (g : Sheet) : Lines :=
  deltaLines (prodLines g.span b.velocity) (prodLines b.den (atStart (nextTime g.position)))

def initialQ (R : ℕ) (b : Anchor) (g : Sheet) : ℚ :=
  b.eq + (radius (deltaLines b.place (atStart g.position)):ℚ)/R + 1/R
def initialV (R : ℕ) (b : Anchor) (g : Sheet) : ℚ :=
  g.long R * b.ev + (radius (misfit b g):ℚ)/((R:ℚ) * lo b.den)

lemma all_vec (a : Vec) (hx : |x| ≤ 1) : ‖vec a x‖ ≤ (Newton.mass a:ℝ) := by
  apply (norm_le_abs _).trans
  rw [Newton.mass,Nat.cast_add,Nat.cast_add]
  exact add_le_add (add_le_add (eval_cost _ hx) (eval_cost _ hx)) (eval_cost _ hx)

lemma all_lines (l : Lines) (hx : |x| ≤ 1) : ‖lines l x‖ ≤ radius l := by
  simp only [lines,Prod.norm_def,radius,Nat.cast_max]
  exact max_le_max (all_vec _ hx) (max_le_max (all_vec _ hx) (all_vec _ hx))

lemma delta_eq (l m : Lines) (x : ℝ) :
    lines (deltaLines l m) x = lines l x - lines m x := by
  simp only [lines,deltaLines,zip3,subV_eq]
  rfl

lemma prod_eq (l : Lines) (z : Coeff) (x : ℝ) :
    lines (prodLines z l) x = ev z x • lines l x := by
  simp only [lines,prodLines,map3,mulV_eq]
  rfl

lemma time_advance (b : Anchor) (g : Sheet) (dq dv : ℚ) (R : ℕ) (x : ℝ) :
    (b.after g dq dv).time R x = b.time R x + timeValue R g.span x := by
  rw [Anchor.after,Anchor.time,Anchor.time,timeValue,timeValue,timeValue,plus_ev,add_div]

variable {b₁ : Anchor}

lemma q_miss (b : Anchor) (g : Sheet) (R : ℕ) (hx : |x| ≤ 1) :
    ‖b.point R x - g.run R x 0‖ ≤
      (radius (deltaLines b.place (atStart g.position)):ℝ)/R := by
  have hh := all_lines (deltaLines b.place (atStart g.position)) hx
  rw [delta_eq] at hh
  rw [Anchor.point,curve,Sheet.run,atTime,net_left,←smul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity),←div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hh (by positivity)

lemma v_miss (b : Anchor) (g : Sheet) {R : ℕ} (hr : 0 < R) (hd : 0 < lo b.den) (hx : |x| ≤ 1) :
    ‖timeValue R g.span x • b.rate x - g.speed R x 0‖ ≤
      (radius (misfit b g):ℝ)/((R:ℝ)*lo b.den) := by
  have hp : (0:ℝ) < lo b.den := by exact_mod_cast hd
  have hs := hp.trans_le (lo_le _ hx)
  have hh := all_lines (misfit b g) hx
  have hi := div_le_div_of_nonneg_right hh (show (0:ℝ) ≤ (R:ℝ)*ev b.den x by positivity)
  rw [misfit,delta_eq,prod_eq,prod_eq] at hi
  have hm : (ev b.den x)⁻¹ * ev b.den x = 1 := inv_mul_cancel₀ hs.ne'
  rw [timeValue,Anchor.rate,Sheet.speed,atTime,net_left,
    show (ev g.span x / R) • ((ev b.den x)⁻¹ • lines b.velocity x) -
        (R:ℝ)⁻¹ • lines (atStart (nextTime g.position)) x =
      ((R:ℝ)*ev b.den x)⁻¹ • (ev g.span x • lines b.velocity x -
        ev b.den x • lines (atStart (nextTime g.position)) x) by
      rw [smul_sub,smul_smul,smul_smul,smul_smul,mul_inv,div_eq_mul_inv,
        mul_assoc _ _ (ev b.den x),hm,mul_one]; congr 2; ring,
    norm_smul,Real.norm_of_nonneg (by positivity),←div_eq_inv_mul]
  refine hi.trans ?_
  exact div_le_div₀ (by positivity) le_rfl (by positivity)
    (mul_le_mul_of_nonneg_left (lo_le _ hx) (by positivity))

lemma At.startq (hb : At R b₁ x F) (hr : 0 < R) (g : Sheet) (hx : |x| ≤ 1) :
    ‖positionError F (g.run R x) (b₁.time R x) (timeValue R g.span x) 0‖ <
      (initialQ R b₁ g:ℝ) := by
  simp only [positionError,mul_zero,add_zero,initialQ,Rat.cast_add,Rat.cast_one,
    Rat.cast_div,Rat.cast_natCast]
  exact lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hb.place (q_miss b₁ g R hx))) (lt_add_of_pos_right _ (by positivity))

lemma At.startv (hb : At R b₁ x F) (hr : 0 < R) (hd : 0 < lo b₁.den) (g : Sheet) (hx : |x| ≤ 1) :
    ‖velocityError F (g.speed R x) (b₁.time R x) (timeValue R g.span x) 0‖ ≤
      (initialV R b₁ g:ℝ) := by
  have hv : |timeValue R g.span x| ≤ (g.long R:ℝ) := by
    simp only [timeValue,abs_div,abs_of_nonneg (show 0 ≤ (R:ℝ) by positivity),Sheet.long,Rat.cast_div,
      Rat.cast_natCast]
    exact div_le_div_of_nonneg_right (eval_cost _ hx) (by positivity)
  simp only [velocityError,mul_zero,add_zero,initialV,Rat.cast_add,Rat.cast_mul,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_intCast]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ?_ (v_miss b₁ g hr hd hx))
  rw [← smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hv hb.rate (norm_nonneg _) ((abs_nonneg _).trans hv)

end Ribbon

end Newton

end ThreeBody.Space
