module

public import ThreeBody.SpaceRarityReach
public import ThreeBody.SpaceSturmBase

/-! # Verifying a polynomial sign on a half-open interval -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open ThreeBody.Space.RootSigns Polynomial

/-- Convert a rational polynomial to the half-line chart
t=(a+b x)/(1+x). The second row represents the positive denominator. -/
def convertRow (a b : ℚ) : Row → Row × Row
  | [] => ([],[1])
  | c::p =>
    let s := convertRow a b p
    let g := Row.plus s.2 (0::s.2)
    (Row.plus (Row.times c g) (Row.plus (Row.times a s.1) (0::Row.times b s.1)),g)

def down (p : Row) : Bool :=
  match p with
  | [] => false
  | c::q => decide (c<0) && q.all (fun u => decide (u≤0))


lemma linear (a b : ℚ) (p : Row) (x : ℝ) :
    (Row.realize (Row.plus (Row.times a p) (0::Row.times b p))).eval x =
      (a+b*x)*(Row.realize p).eval x := by
  simp only [Row.plus_ok,Row.times_ok,Row.realize,eval_add,eval_mul,eval_C,eval_X,Rat.cast_zero]
  ring

lemma denom (p : Row) (x : ℝ) :
    (Row.realize (Row.plus p (0::p))).eval x = (1+x)*(Row.realize p).eval x := by
  simp only [Row.plus_ok,Row.realize,eval_add,eval_mul,eval_C,eval_X,Rat.cast_zero]
  ring

theorem convert_ok (a b : ℚ) (p : Row) {x : ℝ} (hx : 0≤x) :
    let s := convertRow a b p
    0 < (Row.realize s.2).eval x ∧
      (Row.realize s.1).eval x =
        (Row.realize p).eval ((a+b*x)/(1+x)) * (Row.realize s.2).eval x := by
  induction p with
  | nil => simp [convertRow,Row.realize]
  | cons c p ih =>
    dsimp only [convertRow] at ih ⊢
    have hp := ih.1
    have he : 0<(1:ℝ)+x := by positivity
    rw [denom]
    refine ⟨mul_pos he hp,?_⟩
    rw [Row.plus_ok,eval_add,Row.times_ok,eval_mul,eval_C,denom,linear,ih.2,
      Row.realize,eval_add,eval_mul,eval_X,eval_C]
    field_simp
    ring

lemma all_nonpos (p : Row) {x : ℝ} (hx : 0≤x)
    (h : p.all (fun u => decide (u≤0))=true) : (Row.realize p).eval x ≤ 0 := by
  induction p with
  | nil => simp [Row.realize]
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [Row.realize,eval_add,eval_mul,eval_X,eval_C]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hx (ih h.2)) (by exact_mod_cast h.1)

lemma negative {p : Row} (h : down p=true) {x : ℝ} (hx : 0≤x) :
    (Row.realize p).eval x<0 := by
  cases p with
  | nil => contradiction
  | cons c p =>
    simp only [down,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [Row.realize,eval_add,eval_mul,eval_X,eval_C]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hx
      (all_nonpos p hx h.2)) (by exact_mod_cast h.1)

theorem negative_on {a b : ℚ} {p : Row} (h : down (convertRow a b p).1=true)
    {t : ℝ} (hl : a≤t) (hu : t<b) : (Row.realize p).eval t < 0 := by
  let x := (t-a)/(b-t)
  have hd := sub_pos.mpr hu
  have hx : 0≤x := div_nonneg (sub_nonneg.mpr hl) hd.le
  obtain ⟨hp,he⟩ := convert_ok a b p hx
  have hm : ((a:ℝ)+b*x)/(1+x)=t := by
    apply (div_eq_iff (show (1:ℝ)+x≠0 by positivity)).mpr
    unfold x
    field_simp
    ring
  have hn := negative h hx
  rw [he,hm] at hn
  exact neg_of_mul_neg_left hn hp.le

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
