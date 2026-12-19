module

public import Axis.Binomial
public import Axis.Approx

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {a b c d A B' C D : E}

theorem product_error (l : v t≤1)
    (ha : v a≤1) (hb : v b≤1) (hc : v c≤1) (hd : v d≤1)
    (u : v (x-(1+B'*t+C*t^2+D*t^3)) ≤ v t ^ 4)
    (hB : v B'≤1) (hC : v C≤1) (hD : v D≤1) :
    v (x*(a+b*t+c*t^2+d*t^3) -
        (a+(a*B'+b)*t+(a*C+b*B'+c)*t^2+(a*D+b*C+c*B'+d)*t^3)) ≤ v t^4 := by
  have s : v (a+b*t+c*t^2+d*t^3) ≤ 1 :=
    v.map_add_le (v.map_add_le (v.map_add_le ha (boundedMul hb l))
      (boundedMul hc (bpow 2 l))) (boundedMul hd (bpow 3 l))
  have n : v (b*D+c*C+d*B'+(c*D+d*C)*t+d*D*t^2) ≤ 1 :=
    v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (boundedMul hb hD)
        (boundedMul hc hC)) (boundedMul hd hB))
      (boundedMul (v.map_add_le (boundedMul hc hD) (boundedMul hd hC)) l))
        (boundedMul (boundedMul hd hD) (bpow 2 l))
  have E₁ := noAmplify' u s
  have E₂ := noAmplify' (map_pow v t 4).le n
  convert v.map_add_le E₁ E₂ using 2
  ring

variable [CharZero E]

theorem kproduct (h : Zone v B) (l : v t<1)
    (ha : v a≤1) (hb : v b≤1) (hc : v c≤1) (hd : v d≤1)
    (hB : v x≤1) (hC : v y≤1)
    (n : v (z-1)<1) (eq : z^2*(1+(x*t+y*t^2))^3=1) :
    v (z*(a+b*t+c*t^2+d*t^3) -
        (a+(a*b₁ x+b)*t+(a*b₂ x y+b*b₁ x+c)*t^2+
        (a*b₃ x y+b*b₂ x y+c*b₁ x+d)*t^3)) ≤ v t^4 := by
  apply product_error l.le ha hb hc hd (two_terms h hB hC l n eq)
  · unfold b₁; bnd h
  · unfold b₂; bnd h
  · unfold b₃; bnd h

end Axis
