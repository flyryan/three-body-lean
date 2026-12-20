module

public import Jetty.Linear

@[expose] public section
noncomputable section
namespace Jetty
open Set Filter Topology Horizon Brine
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {f g h k : ℝ→ℝ} {A B C E F K H : ps} {x a b c : ℝ}
variable {Ω:Type} [Field Ω] {w v:Profile}
variable {P:Spot Ω w} {u y z d e r:Ω}
namespace Spot
variable (P:Spot Ω w)

lemma differ (x y:ℝ) : P.face (2/3) x-P.face 1 y ≠ 0 := by
  simpa only [map_one,map_neg,one_mul,neg_mul,←sub_eq_add_neg]
    using P.combination 1 (-1) (2/3) 1 x y (by norm_num)

lemma quadratic (x y:ℝ) :
    let t:=P.face (2/3) x
    let r:=P.face 1 y
    7*t^2-21*t*r+12*r^2≠0 := by
  have := P.charzero
  have g:=(Real.sq_sqrt (show (0:ℝ)≤105 by norm_num))
  have h:=(P.combination 14 (-21+√105) (2/3) 1 x y (by
    intro d;rw [show √105=35/3 by linarith] at g;norm_num at g))
  have k:=(P.combination 14 (-21-√105) (2/3) 1 x y (by
    intro d;rw [show √105= -(35/3) by linarith] at g;norm_num at g))
  have r:=congrArg P.ext g
  simp only [map_ofNat,map_neg,map_add,map_sub,map_pow] at r h k
  intro t a e
  apply mul_ne_zero h k
  change (14*t+(-21+P.ext (√105))*a)*(14*t+(-21-P.ext (√105))*a)=0
  linear_combination 28*e-a^2*r

lemma gap_clear {x y:ℝ} (a:Ray A (2/3) x) (k:Ray K 1 y) :
    ∃ c:Ω, Clear P (gap A K) c ∧ c≠0 := by
  have := P.charzero
  exact ⟨_,by simpa only [Nat.cast_ofNat,gap] using ((P.ray a).sub (P.ray k)).scale 6,
    mul_ne_zero (by norm_num) (P.differ x y)⟩

lemma bend_clear {x y:ℝ} (a:Ray A (2/3) x) (k:Ray K 1 y) :
    ∃ c:Ω, Clear P (bend A K) c ∧ c≠0 := by
  have := P.charzero
  have i:=P.ray a
  have j:=P.ray k
  have m:=((i.pow 2).scale 2).mul ((((i.pow 2).scale 7).sub ((i.scale 21).mul j)).add
    ((j.pow 2).scale 12))
  simp only [Nat.cast_ofNat] at m
  exact ⟨_,m,mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (P.face_ne _ _ (by norm_num)))) (P.quadratic x y)⟩

end Spot

end Jetty
