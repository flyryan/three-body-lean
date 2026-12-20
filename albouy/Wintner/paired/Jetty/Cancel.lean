module

public import Jetty.Units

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
variable {a₁ k₁ l₁ p h₁ t₁ t₂:ps}
variable {x₁ x₂ x₃:ℝ}

/-- No unmatched fifth order at a nonreal zero of a stretched squared length. -/
theorem Coasting.obstruction (g:Coasting a₁ k₁ l₁ p h₁ t₁ t₂)
    (a:Ray a₁ (2/3) x₁) (k:Ray k₁ 1 x₂) (l:Ray l₁ 1 x₃)
    (f:Pole P 5 t₁ y) (e:Pole P 3 t₂ z) : y=0 := by
  have := P.charzero
  obtain ⟨r,o,hr⟩:=P.gap_clear a k
  obtain ⟨v,i,hv⟩:=P.bend_clear a k
  obtain ⟨c,d,b,j,q,h⟩:=P.factors a k l
  by_contra n
  have m:=(f.sub (e.raise (by decide : 3<5))).two
  obtain ⟨w',u,uw⟩:=m.nonzero (by decide) (by rw [sub_zero];exact mul_ne_zero (by norm_num) n)
  have w:=(((f.times (o.pow 2)).add (m.times q)).raise (by decide : 5<7)).sub (u.times o)
  rw [←g.eliminate,zero_sub] at w
  have b':=w.over i hv rfl
  have r':=(b'.times j).add (m.raise (by decide : 5<7))
  rw [←g.balance] at r'
  have m':=(b'.times h).sub (r'.over o hr rfl)
  rw [←g.axis] at m'
  have x:=b'.zero_of_rise (by decide) (m'.raise (by decide))
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hr uw)) hv x

end Jetty
