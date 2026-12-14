module

public import ThreeBody.SpaceNewtonSecCharge

/-! # First-order compatibility of the left endpoint, including variable velocity denominators. -/
@[expose] public section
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

def vecFreq (p : Vec) := freq p.1 + freq p.2.1 + freq p.2.2
def lineFreq (p : Lines) := max (vecFreq p.1) (max (vecFreq p.2.1) (vecFreq p.2.2))
def Join (b : Anchor) (g : Sheet) : Prop :=
  (freq b.den:ℤ) ≤ lo b.den ∧
  lineFreq (deltaLines b.place (atStart g.position)) ≤ 512*radius (deltaLines b.place (atStart g.position)) ∧
  lineFreq (misfit b g) ≤ 512*radius (misfit b g)
instance (b : Anchor) (g : Sheet) : Decidable (Join b g) := by unfold Join;infer_instance

lemma vec_lip (p : Vec) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ‖vec p x - vec p y‖ ≤ (vecFreq p:ℝ)*|x-y| := by
  refine (norm_le_abs _).trans ?_
  rw [vecFreq,Nat.cast_add,Nat.cast_add,add_mul,add_mul]
  exact add_le_add (add_le_add (sec_ev _ hx hy) (sec_ev _ hx hy)) (sec_ev _ hx hy)

lemma line_lip {p : Lines} (hp : lineFreq p ≤ 512*radius p) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    Bound |x-y| (radius p) (512*radius p) (lines p x) (lines p y) := by
  refine ⟨all_lines _ hx,all_lines _ hy,?_⟩
  apply le_trans (b:= (lineFreq p:ℝ)*|x-y|) _ (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hp) (abs_nonneg _))
  simp only [lines,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,lineFreq,Nat.cast_max]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (vec_lip _ hx hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · exact (vec_lip _ hx hy).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _))
  exact (vec_lip _ hx hy).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))

lemma denom_lip {p : Coeff} (hp : 0 < lo p) (hs : (freq p:ℤ) ≤ lo p)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    Bound |x-y| (1/lo p) (1/lo p) (ev p x)⁻¹ (ev p y)⁻¹ := by
  have he : 0 < (lo p:ℝ) := by exact_mod_cast hp
  have hf : Bound |x-y| (cost p) (lo p) (ev p x) (ev p y) := by
    refine scal (eval_cost _ hx) (eval_cost _ hy) ((sec_ev p hx hy).trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (abs_nonneg _)
  have ha : Bound |x-y| 1 0 (1:ℝ) 1 := by constructor <;> simp
  have hb := ha.div hf he (lo_le p hx) (lo_le p hy)
  rwa [zero_add,mul_one_div,div_self he.ne',one_div (ev p x),one_div (ev p y)] at hb

lemma pos_join (hj : Join b₁ g) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (R : ℕ) :
    let d := (radius (deltaLines b₁.place (atStart g.position)):ℝ)/R
    ‖(b₁.point R x-g.run R x 0)-(b₁.point R y-g.run R y 0)‖ ≤ 512*d*|x-y| := by
  have he := (line_lip hj.2.1 hx hy).rise
  rw [delta_eq,delta_eq] at he
  dsimp only [Anchor.point,curve,Sheet.run,atTime]
  rw [net_left,net_left,←smul_sub,←smul_sub,←smul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (R:ℝ)⁻¹)).trans_eq
    (by simp only [div_eq_mul_inv];ring)

lemma rate_miss (b : Anchor) (g : Sheet) (hd : 0 < lo b.den) (hx : |x| ≤ 1) (R : ℕ) :
    timeValue R g.span x • b.rate x - g.speed R x 0 =
      (R:ℝ)⁻¹ • ((ev b.den x)⁻¹ • lines (misfit b g) x) := by
  have hp : (0:ℝ) < lo b.den := by exact_mod_cast hd
  have hs := hp.trans_le (lo_le _ hx)
  rw [timeValue,Anchor.rate,Sheet.speed,atTime,net_left,misfit,delta_eq,prod_eq,prod_eq,
    smul_sub,smul_smul,smul_smul,smul_smul,inv_mul_cancel₀ hs.ne',one_smul,smul_sub,smul_smul,
    div_eq_mul_inv]
  congr 2
  ring

lemma vel_join (hj : Join b₁ g) (hd : 0 < lo b₁.den) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (R : ℕ) :
    let d := (radius (misfit b₁ g):ℝ)/((R:ℝ)*lo b₁.den)
    ‖(timeValue R g.span x • b₁.rate x-g.speed R x 0)-
      (timeValue R g.span y • b₁.rate y-g.speed R y 0)‖ ≤ 513*d*|x-y| := by
  have he := ((denom_lip hd hj.1 hx hy).smul (line_lip hj.2.2 hx hy)).rise
  rw [rate_miss _ _ hd hx,rate_miss _ _ hd hy,←smul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (R:ℝ)⁻¹)).trans_eq
    (by simp only [div_eq_mul_inv,mul_inv];ring)

end Ribbon.Sec

end Newton

end ThreeBody.Space
