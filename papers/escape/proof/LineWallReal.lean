import LineWallMeans

/-! A positive hierarchical fraction would force both a symmetric triple and incompatible scalar identities. -/
namespace Three.LineWall
noncomputable section
open ZPlane LogPole LineValue
variable {K : Type*} [Field K] [CharZero K] {i : ℝ →+* K} {a b c w : ℝ} {U V : K}


theorem positive (ha : 0<a) (hb : 0<b) (hc : 0<c) : 0 < weight a b c := by
  unfold weight
  positivity

theorem Means.real (m : Means (i a) (i b) (i c) (i w) U V) :
    4*(a+b+c)*(a*c-b*(a+c)) = 3*w*weight a b c := by
  apply i.injective
  simpa only [weight,map_ofNat,map_add,map_mul,map_sub,map_pow] using m.balance

theorem small (ha : 0<a) (hb : 0<b) (hc : 0<c) (hw : 0<w)
    (m : Means (i a) (i b) (i c) (i w) U V) : b*(a+c)<a*c := by
  have p : 0 < 4*(a+b+c)*(a*c-b*(a+c)) := by
    rw [m.real]
    exact mul_pos (by positivity) (positive ha hb hc)
  exact sub_pos.mp (pos_of_mul_pos_right p (by positivity))

theorem symmetric (ha : 0<a) (hb : 0<b) (hc : 0<c) (hw : 0<w)
    (m : Means (i a) (i b) (i c) (i w) U V)
    (r : (a-c)*(5*a-4*b+5*c) = 0) : a=c := by
  rcases mul_eq_zero.mp r with q | q
  · exact sub_eq_zero.mp q
  have h := small ha hb hc hw m
  exfalso
  have y : (5*a-4*b+5*c)*(a+c)=0 := mul_eq_zero.mpr (Or.inl q)
  nlinarith [mul_pos ha hc]

theorem conflict (ha : 0<a) (hb : 0<b) (hw : 0<w)
    (m : Means (i a) (i b) (i a) (i w) U V)
    (g : 3*w*(3*b^2+6*a*b+2*a^2)=(a-2*b)*(b+2*a)) : False := by
  have e := m.real
  unfold weight at e
  have r : 3*a*w*(2*b^2+21*a*b+4*a^2) = 0 := by
    linear_combination e + 4*a*g
  exact (by positivity : 0 < 3*a*w*(2*b^2+21*a*b+4*a^2)).ne' r

end
end Three.LineWall
