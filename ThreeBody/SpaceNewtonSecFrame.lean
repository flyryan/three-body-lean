module

public import ThreeBody.SpaceNewtonSecJoin

/-! # A lightweight secant comparison price attached to each accepted panel. -/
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

/-- No storage of a new trajectory. The error rate is compared against
a linearly increasing multiple of the two already verified widths. -/
def mult (m : ℕ) : ℚ := 100000*((m:ℚ)+1)

lemma mult_pos (m : ℕ) : 0 < (mult m:ℝ) := by
  unfold mult
  push_cast
  positivity

lemma mult_next (m : ℕ) : 1 ≤ (mult (m+1):ℝ) := by
  unfold mult
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) m]

def fee (C : Setup) (m : ℕ) (b : Anchor) (g : Sheet) (r : Bill) : Tight.Price :=
  let l := g.growth C
  let e := forcing C g r
  let u := (mult m + 1024) * initialQ C.size b g
  let v := (mult m + 1024) * initialV C.size b g
  let c := e+l*u
  let d := l*v
  ⟨l,e,u,v,c,d,l*(12*c+4*d)/(12-l)⟩

def floorBill (r : Bill) (m : ℕ) : Bill := ⟨mult (m+1)*r.dq,(mult (m+1)-1)*r.dv⟩

structure Checked (C : Setup) (m : ℕ) (b : Anchor) (g : Sheet) (r : Bill) : Prop where
  smooth : Mild C g
  joint : Join b g
  small : mult (m+1)*r.dq ≤ 1
  paid : (fee C m b g r).Fits ((floorBill r m).limit (g.short C.size))

def check (C : Setup) (m : ℕ) (b : Anchor) (g : Sheet) (r : Bill) : Bool :=
  light C g &&
    decide (Join b g ∧ mult (m+1)*r.dq ≤ 1 ∧
      (fee C m b g r).Fits ((floorBill r m).limit (g.short C.size)))

theorem check_ok (hc : check C m b₁ g r₁ = true) : Checked C m b₁ g r₁ := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hd,hp,hk⟩ := of_decide_eq_true hb
  exact ⟨light_ok ha,hd,hp,hk⟩

noncomputable def offset (R : ℕ) (b : Anchor) (F : ℝ → Triple3) (x : ℝ) :=
  F (b.time R x)-b.point R x
noncomputable def drift (R : ℕ) (b : Anchor) (F : ℝ → Triple3) (x : ℝ) :=
  deriv F (b.time R x)-b.rate x

structure Together (R m : ℕ) (b : Anchor) (x y : ℝ) (F G : ℝ → Triple3) : Prop where
  pos : Bound |x-y| b.eq ((mult m:ℝ)*b.eq) (offset R b F x) (offset R b G y)
  vel : Bound |x-y| b.ev ((mult m:ℝ)*b.ev) (drift R b F x) (drift R b G y)

lemma Together.head (ht : Together R m b₁ x y F G) : At R b₁ x F :=
  ⟨ht.pos.left,ht.vel.left⟩
lemma Together.tail (ht : Together R m b₁ x y F G) : At R b₁ y G :=
  ⟨ht.pos.right,ht.vel.right⟩

lemma aligned (hx : At R b₁ x F) (hy : At R b₁ y G)
    (hq : offset R b₁ F x = offset R b₁ G y) (hv : drift R b₁ F x = drift R b₁ G y) :
    Together R 0 b₁ x y F G := by
  have hp := (norm_nonneg _).trans hx.place
  have hw := (norm_nonneg _).trans hx.rate
  have hh := mult_pos 0
  exact ⟨⟨hx.place,hy.place,by rw [hq,sub_self,norm_zero]; positivity⟩,
    ⟨hx.rate,hy.rate,by rw [hv,sub_self,norm_zero];positivity⟩⟩

end Ribbon.Sec

end Newton

end ThreeBody.Space
