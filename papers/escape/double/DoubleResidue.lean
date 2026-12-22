import DoubleDegree
import ExitDriftFinal

/-! Exact integration in the two-root character forces equal inverse
height variations, then determines the mixed normal product. -/
namespace Three.DoubleResidue
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitQuartic ExitHermite
open DoubleHermite ExitTrace
variable {K E : Type} [Field K] [Field E] [CharZero K]
  {D : E → E} {s : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m x y w k l : K}

def last (a b h c q t : K) :=
  (a*b*q*(t+h)+b*c*t*(t+h))*size a b h t +
    ExitPair.crossTerm a b h c q t * b^3*radius a t

def tailRow (a b h c q : K) : Row K :=
  ![a*b*q*(h^3+h*b^2)-a^2*b*c*(h^2+b^2)+b^3*(c*a*b+q*a*h),
    a*b*q*(3*h^2+b^2)+b*c*(h^3+h*b^2-a^2*h)+b^3*(c*h+q*(a-b)),
    3*a*b*q*h+b*c*(h^2-b^2)+b^3*c]

omit [CharZero K] in
theorem reduceLast (p : Param i s j) (L : Law D) (d : D s=1) (f : ∀ r,D (i r)=0)
    (a b h c q : K) :
    integrates j D s (i a) (i b) (i h)
      (last (i a) (i b) (i h) (i c) (i q) s -
        radius (i a) s*(value i s (tailRow a b h c q)+i (a*b*q)*s^3)) := by
  have u (a : K) : i a ∈ j.fieldRange := ⟨_,p.base a⟩
  have t : s∈j.fieldRange:=⟨_,p.var⟩
  refine ⟨i b*i c*s*radius (i a) s,?_,?_⟩
  · unfold radius
    repeat' first | apply j.fieldRange.mul_mem | apply j.fieldRange.add_mem |
      apply j.fieldRange.pow_mem | exact t | apply u
  simp [last,tailRow,size,drift,radius,ExitPair.crossTerm,value,map_ofNat,
    sq,prodD L,L.add,d,f]
  ring

def full (a b h c q m x y w k l s : K) :=
  ExitPair.numerator a b h c q m x y w s + k*extra a b h c q s +
    (l-k)*last a b h c q s

theorem required [IsAlgClosed K] (p : Param i s j) (L : Law D)
    (d : D s=1) (f : ∀ r,D (i r)=0) (n : sep a b h) (t : q≠0)
    (e : integrates j D s (i a) (i b) (i h)
      (full (i a) (i b) (i h) (i c) (i q) (i m) (i x) (i y) (i w) (i k) (i l) s)) :
    l=k ∧ w= -k*((a+b)*c+h*q) := by
  have r := (ExitPair.reduction p L d f a b h c q m x y w).combine p L f
    (reduction p L d f a b h c q) 1 k
  rw [map_one,one_mul] at r
  have v := (reduceLast p L d f a b h c q).scale L (f (l-k)) ⟨_,p.base _⟩
  have z := e.sub L (integrates.add L r v)
  let U := (1:K) • ExitPair.row a b h c q m x y w + k • rest a b h c q +
    (l-k) • tailRow a b h c q
  have top : integrates j D s (i a) (i b) (i h)
      (radius (i a) s*(i (U 0)+i (U 1)*s+i (U 2)*s^2+i ((l-k)*(a*b*q))*s^3)) := by
    convert! z using 1
    simp only [full,value,U,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,map_sub]
    ring
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp (DoubleDegree.residue p L d f n top)).resolve_right
    (mul_ne_zero (mul_ne_zero n.1 n.2.1) t))
  refine ⟨eq,DoubleHermite.required (m:=m) (x:=x) (y:=y) p L d f n ?_⟩
  simpa only [full,eq,sub_self,zero_mul,add_zero] using e

end
end Three.DoubleResidue
