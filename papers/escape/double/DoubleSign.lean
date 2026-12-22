import ExitTiltTestsInject

/-! The common variation cannot be hidden by the normal components.
The direction z is real, but coefficients of a dependence can belong
to any extension field. Test on a real vector perpendicular to z. -/
namespace Three.DoubleSign
noncomputable section
open ExitWave
variable {K : Type} [Field K] (i : ℝ →+* K)

def mixed (z : Edge → ℝ) (n : Edge → K) (e f : Edge) :=
  i (z e)*n f+i (z f)*n e

lemma annihilate (z : Edge → ℝ) (n : Edge → K) (r : tri z=0) (t : tri n=0) :
    i ((z .x+z .y)^2)*mixed i z n .x .y + i (z .y^2)*mixed i z n .x .z +
      i (z .x^2)*mixed i z n .y .z = 0 := by
  have a := congrArg i r
  simp only [tri,map_add,map_zero] at a t
  simp only [mixed,map_pow,map_add]
  linear_combination (i (z .y)^2*n .x+i (z .x)^2*n .y)*a +
    (i (z .y)^2*i (z .x)+i (z .x)^2*i (z .y))*t

lemma positive {z : Edge → ℝ} {a b c : ℝ} (r : tri z=0) (v : z≠0)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0 < (z .x+z .y)^2*a + z .y^2*b + z .x^2*c := by
  by_cases h : z .x=0
  · have k : z .y≠0 := by
      intro e
      simp [tri,h,e] at r
      exact v (by funext j; cases j <;> assumption)
    positivity
  positivity

theorem exclude {z : Edge → ℝ} {n : Edge → K} {k : K} {a b c : ℝ}
    (r : tri z=0) (v : z≠0) (t : tri n=0)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (xy : mixed i z n .x .y = -k*i a) (xz : mixed i z n .x .z = -k*i b)
    (yz : mixed i z n .y .z = -k*i c) : k=0 ∧ n=0 := by
  have u := annihilate i z n r t
  rw [xy,xz,yz] at u
  have hk : k=0 := by
    apply (mul_eq_zero.mp (show k*i ((z .x+z .y)^2*a + z .y^2*b + z .x^2*c)=0 from ?_)).resolve_right
    · exact (map_ne_zero_iff i i.injective).mpr (positive r v ha hb hc).ne'
    simp only [map_add,map_mul,map_pow] at u ⊢
    linear_combination -u
  refine ⟨hk,?_⟩
  simp only [mixed,hk,neg_zero,zero_mul] at xy xz yz
  have g := congrArg i r
  simp only [tri,map_add,map_zero] at g t
  have xx : 2*i (z .x)*n .x=0 := by
    linear_combination n .x*g+i (z .x)*t-xy-xz
  have yy : 2*i (z .y)*n .y=0 := by
    linear_combination n .y*g+i (z .y)*t-xy-yz
  have two : (2:K)≠0 := by simpa only [map_ofNat] using
    (map_ne_zero_iff i i.injective).mpr (by norm_num : (2:ℝ)≠0)
  by_cases h : z .x=0
  · have y : z .y≠0 := by
      intro e
      simp [tri,h,e] at r
      exact v (by funext j; cases j <;> assumption)
    have y' := (map_ne_zero_iff i i.injective).mpr y
    have ny := (mul_eq_zero.mp yy).resolve_left (mul_ne_zero two y')
    simp [ny,y'] at xy yz
    funext j; cases j <;> assumption
  have x' := (map_ne_zero_iff i i.injective).mpr h
  have nx := (mul_eq_zero.mp xx).resolve_left (mul_ne_zero two x')
  simp [nx,x'] at xy xz
  funext j; cases j <;> assumption

end
end Three.DoubleSign
