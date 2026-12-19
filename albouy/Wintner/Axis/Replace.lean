module

public import Axis.RadialTriple

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {A : Cluster ι B} {R : Rest ι B} {ξ P : E}


theorem substitute {u U a b c d : E} (k : v (x-(u+a*y+c*y^2)) ≤ v y^3)
    (a' : v (a-b)≤r) (c' : v (c-d)≤r) (u' : v (u-U)≤s)
    (p : v y ≤ 1) : v (x-(U+b*y+d*y^2)) ≤ max (max s (r*v y)) (v y^3) := by
  rw [max_comm]
  have e := bmul a' (le_refl (v y))
  have f := bmul c' (le_refl (v y))
  have l := v.map_add_le e (noAmplify' f p)
  have n := v.map_add_le (u'.trans (le_max_left s _)) (l.trans (le_max_right s _))
  apply err_max k
  convert n using 2; ring

variable [IsAlgClosed E] [CharZero E]
theorem F_near (h : Zone v B) (l : v t<1) (p : v y<1) :
    v (valA v t y-((1+3/4*t+(-5/32)*t^2)+(-1/2)*y+3/8*y^2)) ≤
      max (max (v t^3) (v t*v y)) (v y^3) :=
  substitute (truncate3 (F_cubic h l p) p.le (F₃_error h l).left)
    (F₁_error h l).error (F₂_error h l).error (F_axis h l) p.le

theorem G_near (h : Zone v B) (l : v t<1) (p : v y<1) :
    v (gradA v t y-((-1/2+3/8*t)+3/4*y+(-15/16)*y^2)) ≤
      max (max (v t^2) (v t*v y)) (v y^3) :=
  substitute (truncate3 (G_cubic h l p) p.le (G₃_error h l).left)
    (G₁_error h l).error (G₂_error h l).error (G_axis h l) p.le

end Axis
