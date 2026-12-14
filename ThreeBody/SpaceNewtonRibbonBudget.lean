module

public import ThreeBody.SpaceNewtonRibbonConnection

/-! # Compute a rational quartic comparison on a variable physical-time grid -/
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

/-- Data at the upper edge of one normalized time panel. Error widths
are rounded up to a multiple of 1/R for the next panel. -/
structure Bill where
  dq : ℚ
  dv : ℚ

def Bill.limit (r : Bill) (h : ℚ) : Panel :=
  ⟨1,h,0,r.dq,r.dv,default,default⟩

def price (C : Setup) (b : Anchor) (g : Sheet) : Tight.Price :=
  let l := g.growth C
  let e := g.noise C
  let u := initialQ C.size b g
  let v := initialV C.size b g
  let c := e+l*u
  let d := l*v
  ⟨l,e,u,v,c,d,l*(12*c+4*d)/(12-l)⟩

def up (R : ℕ) (x : ℚ) : ℚ := (⌈x*R⌉:ℤ) / (R:ℚ)

def bid (R : ℕ) (h : ℚ) (p : Tight.Price) : Bill :=
  let q := up R (p.a+p.b+p.c/2+p.d/6+p.e/24)
  let s := max (p.b+p.c+p.d/2+p.e/6) (p.error+p.slope*q)
  ⟨q,up R (s/h)⟩

structure Paid (C : Setup) (b : Anchor) (g : Sheet) (r : Bill) : Prop where
  den : 0 < lo b.den
  fence : g.Fence C r.dq
  dv : 0 ≤ r.dv
  safe : (price C b g).Fits (r.limit (g.short C.size))

def affordable (C : Setup) (b : Anchor) (g : Sheet) (p : Tight.Price) (r : Bill) : Bool :=
  decide (0 < lo b.den ∧ g.Fence C r.dq ∧ 0 ≤ r.dv ∧ p.Fits (r.limit (g.short C.size)))

/-- Failure gives no dynamical conclusion. -/
def purchase (C : Setup) (b : Anchor) (g : Sheet) : Option Bill :=
  let p := price C b g
  let r := bid C.size (g.short C.size) p
  if affordable C b g p r then some r else none

variable {b₁ : Anchor} {r₁ : Bill}

theorem purchase_ok (hh : purchase C b₁ g = some r₁) : Paid C b₁ g r₁ := by
  unfold purchase at hh
  dsimp only at hh
  split at hh
  · rename_i h
    cases Option.some.inj hh
    obtain ⟨hd,hg,hs,hp⟩ := of_decide_eq_true h
    exact ⟨hd,hg,hs,hp⟩
  contradiction

lemma Paid.bounds (hh : Paid C b₁ g r₁) :
    let p := price C b₁ g
    Tight.Barrier p.a p.b p.c p.d p.e p.slope p.error ∧
    Tight.height p.a p.b p.c p.d p.e 1 ≤ (r₁.dq:ℝ) ∧
    Tight.pace p.b p.c p.d p.e 1 ≤ (g.short C.size:ℝ) * r₁.dv ∧
    (p.error:ℝ)+p.slope*r₁.dq ≤ (g.short C.size:ℝ) * r₁.dv := by
  have ha := hh.safe.budget
  have hv := ha.vel
  have hw := ha.acc
  simp only [Bill.limit,abs_of_pos hh.fence.positive] at hv hw
  exact ⟨ha.limit,ha.pos,hv,hw⟩

lemma in_unit (ht : t ∈ Icc (0:ℝ) 1) : |t| ≤ 1 := by
  rw [abs_of_nonneg ht.1]
  exact ht.2

end Ribbon

end Newton

end ThreeBody.Space
