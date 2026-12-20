module

public import Jetty.Pole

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
def Ray (A:ps) (c x:ℝ) := (1+pc x*px)*A=pc c

namespace Spot

variable (P:Spot Ω w)

include P in
lemma charzero : CharZero Ω where
  cast_injective m n h:=by
    apply Nat.cast_injective (R:=ℝ)
    apply P.ext.injective
    simpa only [map_natCast] using h

def far (x:ℝ) := 1+P.ext x*P.pt
def face (a x:ℝ) := P.ext a/P.far x

lemma far_ne (x:ℝ) : P.far x≠0 :=
  fun h=>one_ne_zero (P.linear 1 x (by rw [map_one];exact h)).1

lemma face_ne (a x:ℝ) (e : a≠0) : P.face a x ≠ 0 :=
  div_ne_zero ((map_ne_zero_iff P.ext P.ext.injective).mpr e) (P.far_ne x)

lemma combination (a b c d x y:ℝ) (e : a*c+b*d≠0) :
    P.ext a*P.face c x+P.ext b*P.face d y≠0 := by
  intro k
  unfold face at k
  have h:=P.far_ne x
  have g:=P.far_ne y
  field_simp at k
  apply e
  have q : P.ext (a*c+b*d)+P.ext (a*c*y+b*d*x)*P.pt=0 := by
    simp only [map_add,map_mul]
    unfold far at k
    linear_combination k
  exact (P.linear _ _ q).1

lemma ray (p:Ray A a x) : Clear P A (P.face a x) :=
  (Clear.fixed a).over ((Clear.one P).add ((Clear.fixed x).mul Clear.variableX))
    (P.far_ne x) p.symm

end Spot

end Jetty
