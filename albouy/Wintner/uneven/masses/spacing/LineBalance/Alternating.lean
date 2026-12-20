module

public import LineCensus.Scaling
public import Four.Labels
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace LineBalance
open Four LineCensus Set
open scoped Matrix Classical

variable {X m n : Label→ℝ} {κ ρ a b c t : ℝ}

/-- Equal accelerations are possible for signed weights, whose signs must alternate. -/
def Alternates (m : Label→ℝ) : Prop := m 0<0 ∧ 0<m 1 ∧ m 2<0 ∧ 0<m 3

private lemma invert {p q r s t u a b c d w : ℝ}
    (p₀ : 0<p) (_q₀ : 0<q) (r₀ : 0<r) (s₀ : 0<s) (t₀ : 0<t) (_u₀ : 0<u)
    (pq : q<p) (qr : r<q) (tu : t<u) (rt : r<t)
    (k₀ :  p*b+q*c+r*d=w)
    (k₁ : -p*a+s*c+t*d=w)
    (k₂ : -q*a-s*b+u*d=w)
    (k₃ : -r*a-t*b-u*c=w) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∨
    a<0 ∧ 0<b ∧ c<0 ∧ 0<d ∨ 0<a ∧ b<0 ∧ 0<c ∧ d<0 := by
  let Δ:=p*u-q*t+r*s
  have z : 0<Δ:=
    add_pos (sub_pos.mpr (mul_lt_mul pq tu.le t₀ p₀.le)) (mul_pos r₀ s₀)
  have A:Δ*a=-(u-t+s)*w:=by
    dsimp [Δ]
    linear_combination -u*k₁+t*k₂-s*k₃
  have B:Δ*b=(u-r+q)*w:=by
    dsimp [Δ]
    linear_combination u*k₀-r*k₂+q*k₃
  have C:Δ*c=-(t-r+p)*w:=by
    dsimp [Δ]
    linear_combination -t*k₀+r*k₁-p*k₃
  have D:Δ*d=(s-q+p)*w:=by
    dsimp [Δ]
    linear_combination s*k₀-q*k₁+p*k₂
  have a₀ : 0<u-t+s:=by linarith
  have b₀ : 0<u-r+q:=by linarith
  have c₀ : 0<t-r+p:=by linarith
  have d₀ : 0<s-q+p:=by linarith
  have hn (y : ℝ) : Δ*y<0 ↔ y<0 := by
    simpa only [mul_zero] using (show Δ*y<Δ*0 ↔ y<0 from mul_lt_mul_iff_right₀ z)
  rcases lt_trichotomy 0 w with h|h|h
  · refine .inr (.inl ?_)
    rw [←hn _,←mul_pos_iff_of_pos_left z,
      show c<0 ↔ Δ*c<0 from (hn _).symm,
      show 0<d ↔ 0<Δ*d from (mul_pos_iff_of_pos_left z).symm,A,B,C,D]
    exact ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos a₀) h,mul_pos b₀ h,
      mul_neg_of_neg_of_pos (neg_neg_of_pos c₀) h,mul_pos d₀ h⟩
  · simp only [←h,mul_zero,mul_eq_zero,z.ne',false_or] at A B C D
    exact .inl ⟨A,B,C,D⟩
  refine .inr (.inr ?_)
  rw [←mul_pos_iff_of_pos_left z,←hn _,
    show 0<c ↔ 0<Δ*c from (mul_pos_iff_of_pos_left z).symm,
    show d<0 ↔ Δ*d<0 from (hn _).symm,A,B,C,D]
  exact ⟨mul_pos_of_neg_of_neg (neg_neg_of_pos a₀) h,mul_neg_of_pos_of_neg b₀ h,
    mul_pos_of_neg_of_neg (neg_neg_of_pos c₀) h,mul_neg_of_pos_of_neg d₀ h⟩

lemma steep (s : StrictMono X) {i j k l : Label} (a : i<j)
    (h : X j-X i<X l-X k) : radial (X l-X k)<radial (X j-X i) := by
  have u:=sub_pos.mpr (s a)
  rw [radial_pos u,radial_pos (u.trans h)]
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos u) (pow_lt_pow_left₀ h u.le (by decide))

theorem alternating (s : StrictMono X) (h : ∀ i,draw m X i=t) :
    m=0 ∨ Alternates m ∨ Alternates (-m) := by
  have g (i j : Label) (e : i<j) : 0<radial (X j-X i):=by
    rw [radial_pos (sub_pos.mpr (s e))]
    exact one_div_pos.mpr (sq_pos_of_pos (sub_pos.mpr (s e)))
  have z (i j : Label) : radial (X i-X j)= -radial (X j-X i):=by
    rw [←radial_neg,neg_sub]
  have w₀:=h 0
  have w₁:=h 1
  have w₂:=h 2
  have w₃:=h 3
  have r : radial 0=0:=by simp [radial]
  simp only [draw,Label,Fin.sum_univ_four,sub_self,r,mul_zero,zero_add,add_zero] at w₀ w₁ w₂ w₃
  rw [z 0 1] at w₁
  rw [z 0 2,z 1 2] at w₂
  rw [z 0 3,z 1 3,z 2 3] at w₃
  have b:=s (show (0:Label)<1 by decide)
  have c:=s (show (1:Label)<2 by decide)
  have d:=s (show (2:Label)<3 by decide)
  obtain ⟨a₀,a₁,a₂,a₃⟩|f|⟨a₀,a₁,a₂,a₃⟩:=invert
    (a:=m 0) (b:=m 1) (c:=m 2) (d:=m 3) (w:=t)
    (g 0 1 (by decide)) (g 0 2 (by decide)) (g 0 3 (by decide))
    (g 1 2 (by decide)) (g 1 3 (by decide)) (g 2 3 (by decide))
    (steep s (by decide) (by linarith)) (steep s (by decide) (by linarith))
    (steep s (by decide) (by linarith)) (steep s (by decide) (by linarith))
    (by linarith only [w₀]) (by linarith only [w₁]) (by linarith only [w₂]) (by linarith only [w₃])
  · left
    funext i
    fin_cases i
    exacts [a₀,a₁,a₂,a₃]
  · exact .inr (.inl f)
  exact .inr (.inr ⟨neg_neg_of_pos a₀,neg_pos.mpr a₁,neg_neg_of_pos a₂,neg_pos.mpr a₃⟩)

end LineBalance
