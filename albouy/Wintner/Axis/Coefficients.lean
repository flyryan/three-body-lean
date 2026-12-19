module

public import Axis.Active

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}


def pA (t : E) := 1+3*t/2+t^2/2
def pB (t : E) := 1+3*t+3*t^2/2
def pC (t : E) := 3*t/2+3*t^2/2
def pD (t : E) := t^2/2

def F₀ (v : Valuation E Γ) (t : E) := cube v t 0*pA t
def F₁ (v : Valuation E Γ) (t : E) := cube v t 0*(pA t*b₁ (U t)+pB t)
def F₂ (v : Valuation E Γ) (t : E) := cube v t 0*(pA t*b₂ (U t) (W t)+pB t*b₁ (U t)+pC t)
def F₃ (v : Valuation E Γ) (t : E) := cube v t 0*(pA t*b₃ (U t) (W t)+pB t*b₂ (U t) (W t)+
    pC t*b₁ (U t)+pD t)
def G₀ (v : Valuation E Γ) (t : E) := cube v t 0*(-1/2)
def G₁ (v : Valuation E Γ) (t : E) := cube v t 0*(-1/2*b₁ (U t))
def G₂ (v : Valuation E Γ) (t : E) := cube v t 0*(-1/2*b₂ (U t) (W t))
def G₃ (v : Valuation E Γ) (t : E) := cube v t 0*(-1/2*b₃ (U t) (W t))

variable [CharZero E] [IsAlgClosed E]

set_option maxHeartbeats 800000 in
theorem F_cubic (h : Zone v B) (a : v t < 1) (b : v y < 1) :
    v (valA v t y-(F₀ v t+F₁ v t*y+F₂ v t*y^2+F₃ v t*y^3)) ≤ v y^4 := by
  obtain ⟨n,e⟩ := cube_ratio h a b
  have K := kproduct h b (a:=pA t) (b:=pB t) (c:=pC t) (d:=pD t)
    (by unfold pA; bnd h) (by unfold pB; bnd h)
    (by unfold pC; bnd h) (by unfold pD; bnd h)
    (U_error h a).left (W_error h a).left n e
  have d := cube_base h a
  have S := noAmplify d.left K
  rw [mul_sub, ←mul_assoc, mul_div_cancel₀ _ (unit_nz (d.sameValue a (map_one v)))] at S
  convert S using 2
  unfold valA F₀ F₁ F₂ F₃ pA pB pC pD square
  ring

theorem G_cubic (h : Zone v B) (a : v t < 1) (b : v y < 1) :
    v (gradA v t y-(G₀ v t+G₁ v t*y+G₂ v t*y^2+G₃ v t*y^3)) ≤ v y^4 := by
  obtain ⟨n,e⟩ := cube_ratio h a b
  have K := two_terms h (U_error h a).left (W_error h a).left b n e
  have d := cube_base h a
  have S := noAmplify' (noAmplify d.left K) (show v (-1/2:E) ≤ 1 by bnd h)
  rw [mul_sub, mul_div_cancel₀ _ (unit_nz (d.sameValue a (map_one v)))] at S
  convert S using 2
  unfold gradA G₀ G₁ G₂ G₃
  ring

end Axis
