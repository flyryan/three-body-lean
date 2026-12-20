module

public import Moor.Common

@[expose] public section
noncomputable section
namespace Moor
open Set Filter Topology Brine Horizon Jetty
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {A B C₀ E F P Q T H : ps} {a b j c h t : ℝ}
variable {f g l z : ℝ→ℝ} {p q : Deck} {i n k m : ℕ}
lemma suspend (v:Shift 3 A B C₀ P Q T H) :
    Coasting A B C₀ (px*P) (px*Q) (px*T) (px*H):=by
  have q : pc (↑(3:ℕ)/3:ℝ)=1:=by norm_num
  refine ⟨v.toCoefficients,?_,?_,?_⟩
  · linear_combination px*v.line
  · rw [δ_mul,δ_X,v.power,q];ring
  rw [δ_mul,δ_X,v.angle,q];ring

section

variable {Ω:Type} [Field Ω] {w v:Profile}
variable {O:Spot Ω w} {u y z d e r:Ω}
variable {a₁ k₁ l₁ p h₁ t₁ t₂:ps}
variable {x₁ x₂ x₃:ℝ}

/-- No unmatched seventh order at a nonreal zero of a stretched squared length. -/
theorem seventh (g:Coasting a₁ k₁ l₁ p h₁ t₁ t₂)
    (a:Ray a₁ (2/3) x₁) (k:Ray k₁ 1 x₂) (l:Ray l₁ 1 x₃)
    (f:Pole O 7 t₁ y) (e:Pole O 5 t₂ z) : y=0 := by
  have := O.charzero
  obtain ⟨r,o,hr⟩:=O.gap_clear a k
  obtain ⟨v,i,hv⟩:=O.bend_clear a k
  obtain ⟨c,d,b,j,q,h⟩:=O.factors a k l
  by_contra n
  have m:=(f.sub (e.raise (by decide : 5<7))).two
  obtain ⟨w',u,uw⟩:=m.nonzero (by decide) (by rw [sub_zero];exact mul_ne_zero (by norm_num) n)
  have w:=(((f.times (o.pow 2)).add (m.times q)).raise (by decide : 7<9)).sub (u.times o)
  rw [←g.eliminate,zero_sub] at w
  have b':=w.over i hv rfl
  have r':=(b'.times j).add (m.raise (by decide : 7<9))
  rw [←g.balance] at r'
  have m':=(b'.times h).sub (r'.over o hr rfl)
  rw [←g.axis] at m'
  have x:=b'.zero_of_rise (by decide) (m'.raise (by decide))
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hr uw)) hv x


lemma angle_zero (g:Shift 3 a₁ k₁ l₁ p h₁ t₁ t₂)
    (a:Ray a₁ (2/3) x₁) (k:Ray k₁ 1 x₂) (l:Ray l₁ 1 x₃)
    (f:Pole O 7 t₁ y) (e:Pole O 5 t₂ z) : y=0 := by
  have h:=seventh (suspend g) a k l (f.times Clear.variableX) (e.times Clear.variableX)
  have r:O.pt≠0:=by
    intro t
    have u:=O.linear 0 1 (by rw [t,map_zero,zero_add,mul_zero])
    exact one_ne_zero u.2
  exact Or.resolve_left (mul_eq_zero.mp h) r
end

end Moor
