import ExitPairFinal

/-! The pair obstruction when the three inverse heights have a common
variation. The mixed character sees that variation even after the
residues at infinity have cancelled. -/
namespace Three.DoubleHermite
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitQuartic ExitHermite
variable {K E : Type} [Field K] [Field E] [CharZero K]
  {D : E → E} {s : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m x y w k : K}

def extra (a b h c q t : K) :=
  (a*b*q*h+c*(a+b)*t*(t+h))*size a b h t +
    ExitPair.crossTerm a b h c q t * (a^3*radius b (t+h)+b^3*radius a t)

def cubic (a b h c q t : K) :=
  c*(a+b)*t^3+(2*a^2*b*c+a^2*h*q)*t-a^4*q+a^3*b*q-a^3*c*h

def slope (a b h c q t : K) :=
  3*c*(a+b)*t^2+2*a^2*b*c+a^2*h*q

def rest (a b h c q : K) : Row K :=
  ![c*(-a^3*h^2-a^2*b^3-a^2*b*h^2+a*b^4)+q*(-a^4*h+a^3*b*h+2*a*b^3*h+a*b*h^3),
    c*(-a^3*h+a*b^2*h+a*h^3+2*b^3*h+b*h^3)+q*(-a^4+a^3*b+a^2*h^2+a*b^3+2*a*b*h^2-b^4),
    c*(a^2*b-a*b^2+a*h^2+b*h^2)+q*(a^2*h+a*b*h)]

omit [CharZero K] in
theorem projection (a b h c q : K) :
    test a b h (rest a b h c q) = -(a*b^2)*((a-b)^2+h^2)*((a+b)*c+h*q) := by
  simp [test,rest]
  ring

set_option maxHeartbeats 750000 in
omit [CharZero K] in
theorem divide (i : K →+* E) (a b h c q : K) (t : E) :
    size (i a) (i b) (i h) t * slope (i a) (i b) (i h) (i c) (i q) t -
      drift (i a) (i b) (i h) t * cubic (i a) (i b) (i h) (i c) (i q) t =
    extra (i a) (i b) (i h) (i c) (i q) t - radius (i a) t*value i t (rest a b h c q) := by
  simp [slope,cubic,extra,drift,size,radius,ExitPair.crossTerm,value,rest,map_ofNat]
  ring

omit [CharZero K] in
theorem reduction (p : Param i s j) (l : Law D) (d : D s=1) (f : ∀ r,D (i r)=0)
    (a b h c q : K) :
    reduce i j D s a b h (extra (i a) (i b) (i h) (i c) (i q) s) (rest a b h c q) := by
  have u (a : K) : i a ∈ j.fieldRange := ⟨_,p.base a⟩
  have t : s∈j.fieldRange:=⟨_,p.var⟩
  refine ⟨cubic (i a) (i b) (i h) (i c) (i q) s,?_,?_⟩
  · unfold cubic
    repeat' first | apply j.fieldRange.sub_mem | apply j.fieldRange.mul_mem |
      apply j.fieldRange.add_mem | apply j.fieldRange.pow_mem | exact t | apply u |
      exact ofNat_mem _ _
  rw [← divide]
  congr 2
  simp only [cubic,slope,pow_succ,pow_zero,one_mul,l.add,l.sub,prodD l,d,f,
    show D (2:E)=0 by simpa only [map_ofNat] using f 2]
  ring

theorem required [IsAlgClosed K] (p : Param i s j) (l : Law D)
    (d : D s=1) (f : ∀ a,D (i a)=0) (n : sep a b h)
    (e : integrates j D s (i a) (i b) (i h)
      (ExitPair.numerator (i a) (i b) (i h) (i c) (i q) (i m) (i x) (i y) (i w) s +
        i k * extra (i a) (i b) (i h) (i c) (i q) s)) :
    w = -k*((a+b)*c+h*q) := by
  have r := (ExitPair.reduction p l d f a b h c q m x y w).combine p l f
    (reduction p l d f a b h c q) 1 k
  rw [map_one,one_mul] at r
  have z := ExitHermite.cancel (r.needed p l d f n e)
  rw [combine,ExitPair.projection,projection,one_mul] at z
  apply mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero n.1 (pow_ne_zero 2 n.2.1)) (mul_ne_zero_iff.mp n.2.2).1))
  linear_combination z

end
end Three.DoubleHermite
