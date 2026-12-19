module

public import Tilt.Shrink
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Eliminate the exceptional constant shapes before using the valuation proof. -/
@[expose] public section
noncomputable section
namespace Tilt
variable {F : Type} [Field F] [Algebra ℝ F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {R w : F} {K : ℝ} {i j k : Edge F}

theorem lift_pos {x : ℝ} (h : 0 < x) : 0 < algebraMap ℝ F x := by
  have e : 0 < √x := Real.sqrt_pos.mpr h
  have p := sq_pos_of_ne_zero ((map_ne_zero (algebraMap ℝ F)).mpr e.ne')
  rwa [← map_pow,Real.sq_sqrt h.le] at p

theorem lift_lt {x y : ℝ} (h : x < y) : algebraMap ℝ F x < algebraMap ℝ F y := by
  have p := lift_pos (F:=F) (sub_pos.mpr h)
  rwa [map_sub,sub_pos] at p

def Edge.extra (i : Edge F) := algebraMap ℝ F i.μ * (i.A*i.B)^2 / i.d^5

theorem Turning.extra_pos (t : Turning D R i) (hd : 0 < i.d) : 0 < i.extra :=
  div_pos (mul_pos (lift_pos t.mass) (sq_pos_of_ne_zero (mul_ne_zero t.an t.bn)))
    (pow_pos hd _)

theorem Turning.cross (t : Turning D R i) (h : Kills D ℝ) (e : D R = 0) :
    D i.c = i.b - i.a + 3*(R-1)*i.extra := by
  simp only [Edge.c, Edge.b, Edge.a, Edge.extra, Edge.weight,
    D.leibniz,D.leibniz_div,D.leibniz_pow,smul_eq_mul,map_neg,h i.μ,t.dA,t.dB,
    t.deriv,e,nsmul_eq_mul,Nat.cast_ofNat,Nat.reduceSub]
  have := t.nz
  field_simp
  ring

theorem Turning.static (t : Turning D R i) (e : D i.d = 0) :
    D R * i.A + 2*(R-1)*i.B = 0 := by
  rw [t.deriv] at e
  have hh := (div_eq_zero_iff.mp e).resolve_right (mul_ne_zero (by norm_num) t.nz)
  apply mul_right_cancel₀ t.an
  linear_combination hh

theorem eliminate (hh : Kills D ℝ) (hk : 1 < K) (hr : R ≠ 0) (hw : w ≠ 0)
    (t : Turning D R i) (u : Turning D R j) (v : Turning D R k)
    (pi : 0 < i.d) (pj : 0 < j.d) (pk : 0 < k.d)
    (a : Pair i j) (b : Pair i k) (c : Pair j k)
    (sa : i.A+j.A+k.A=0) (sb : i.B+j.B+k.B=0)
    (e₁ : w * D R = 8*(i.c+j.c+k.c)/3)
    (e₂ : D (D R) = 8*(R-algebraMap ℝ F K)+8*(i.a+j.a+k.a-(i.b+j.b+k.b))/w)
    (e₃ : 2*R*D (D w)+D R*D w+(8*algebraMap ℝ F K-6*R)*w+8*(i.b+j.b+k.b)=0) :
    False := by
  have dc (e : D R = 0) :
      i.a+j.a+k.a-(i.b+j.b+k.b) = 3*(R-1)*(i.extra+j.extra+k.extra) := by
    have g : i.c+j.c+k.c = 0 := by
      rw [e] at e₁
      linear_combination -3*e₁/8
    have z := congrArg D g
    rw [map_add,map_add,t.cross hh e,u.cross hh e,v.cross hh e,map_zero] at z
    linear_combination -z
  have high : (1:F) < algebraMap ℝ F K := by simpa using lift_lt (F:=F) hk
  have comp (e : D R = 0) :
      0 = 8*(R-algebraMap ℝ F K)+8*(3*(R-1)*(i.extra+j.extra+k.extra))/w := by
    rw [e,map_zero,dc e] at e₂
    exact e₂
  have diff : R ≠ algebraMap ℝ F K := by
    intro eq
    have z := comp (by rw [eq,hh])
    rw [eq,sub_self,mul_zero,zero_add] at z
    have pos := add_pos (add_pos (t.extra_pos pi) (u.extra_pos pj)) (v.extra_pos pk)
    exact div_ne_zero (by have := sub_pos.mpr high; positivity) hw z.symm
  have m : Motion D R w K i j k :=
    ⟨⟨hh,hk,hr,hw,diff,e₁,e₂,e₃⟩,t,u,v,a,b,c,sa,sb⟩
  have ti := t.static (by by_contra z; exact m.absolute z)
  have tj := u.static (by by_contra z; exact m.turn.absolute z)
  obtain ⟨x,hx,ex⟩ := a.det
  have eq : R = 1 := by
    apply mul_right_cancel₀ ((map_ne_zero (algebraMap ℝ F)).mpr hx)
    rw [← ex]
    linear_combination (i.A*tj - j.A*ti)/2
  have z := comp (by rw [eq,D.map_one_eq_zero])
  rw [eq,sub_self,mul_zero,zero_mul,mul_zero,zero_div,add_zero] at z
  exact (mul_neg_of_pos_of_neg (show (0:F)<8 by norm_num) (sub_neg.mpr high)).ne z.symm

end Tilt
