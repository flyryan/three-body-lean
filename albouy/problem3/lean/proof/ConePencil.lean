import PositionTangent

/-! A quadratic with no split member in its pencil with T has no
proper factorization modulo T. This includes the exceptional quadratics
for free-line intersections. -/
namespace Three
noncomputable section
open MvPolynomial
variable {K E : Type} [Field K] [Field E] {T p q r : Poly K}

def Pencil (T q : Poly K) := ∀ c : K, ∃ x y a, testDisc (q-T*C c) x y a

lemma small_multiple (h : Hom 2 T) (t : T≠0) (d : q.totalDegree≤2)
    (e : T∣q) : ∃ c, q=T*C c := by
  by_cases z : q=0
  · exact ⟨0,by rw [z,map_zero,mul_zero]⟩
  obtain ⟨b,rfl⟩ := e
  rw [totalDegree_mul_of_isDomain t (right_ne_zero_of_mul z),hom_deg h t] at d
  exact ⟨b.coeff 0,congrArg (fun y => T*y) (totalDegree_eq_zero_iff_eq_C.mp
    (show b.totalDegree=0 by omega))⟩

lemma Pencil.nonzero (n : Pencil T q) (h : Hom 2 T) (t : T≠0) (d : q.totalDegree≤2) :
    cut T q≠0 := by
  intro z
  obtain ⟨c,a⟩ := small_multiple h t d (cut_zero.mp z)
  obtain ⟨x,y,b,k⟩ := n c
  exact k.1 (k.2.2.1.symm.trans (by rw [a,sub_self,map_zero]))

lemma Pencil.factor [CharZero K] (n : Pencil T q) (no : RealRoot K)
    (h : Hom 2 T) (t : Prime T) (d : q.totalDegree≤2)
    (b : cut T q=cut T p*cut T r) : IsUnit (cut T p) ∨ IsUnit (cut T r) := by
  obtain ⟨u,e,m⟩ := least_lift T p
  obtain ⟨v,f,l⟩ := least_lift T r
  rw [←e,←f] at b ⊢
  have nz := n.nonzero h t.ne_zero d
  have w : u*v≠0 := by
    intro z
    rw [←map_mul,z,map_zero] at b
    exact nz b
  have a := left_ne_zero_of_mul w
  have j := right_ne_zero_of_mul w
  have y : 0<T.totalDegree := by rw [hom_deg h t.ne_zero];decide
  have i := product_leading (H:=headForm T) (by rw [hom_head h t.ne_zero];exact t)
    (dvd_refl _) (m.top y a) (l.top y j) a j
  have k := (i _ (b.trans (map_mul (cut T) u v).symm)).trans d
  have z := (totalDegree_sub _ _).trans (max_le d k)
  obtain ⟨c,ec⟩ := small_multiple h t.ne_zero z (cut_zero.mp
    (by rw [map_sub,b,map_mul,sub_self]))
  obtain ⟨x,r',s,g⟩ := n c
  rw [←ec,sub_sub_cancel] at g
  by_contra! bad
  have du := poly_high a (fun z => bad.1 (z.map (cut T)))
  have dv := poly_high j (fun z => bad.2 (z.map (cut T)))
  rw [totalDegree_mul_of_isDomain a j] at k
  exact nonsplit no (by omega : u.totalDegree≤1) (by omega : v.totalDegree≤1) g

lemma cut_not_unit {φ : Poly K →+* E} (t : φ T=0) (q0 : φ q=0) : ¬IsUnit (cut T q) := by
  intro v
  obtain ⟨r,u,e⟩ := cut_dvd.mp (show cut T q∣cut T 1 from v.dvd)
  have h := congrArg φ e
  rw [map_sub,map_mul,map_mul,q0,t,zero_mul,zero_mul,map_one,sub_zero] at h
  exact one_ne_zero h

lemma Pencil.avoid [CharZero K] (n : Pencil T q) (no : RealRoot K)
    (h : Hom 2 T) (t : Prime T) (d : q.totalDegree≤2) {ψ : Poly K →+* E}
    (k : PairKernel ψ T p) {σ : K →+* K} (s : MvPolynomial.map σ T=T)
    (u : MvPolynomial.map σ q=q) (b : ψ (MvPolynomial.map σ p)≠0) : ψ q≠0 := by
  intro z
  obtain ⟨r,e⟩ := cut_dvd.mp ((k q).mp z)
  have l := cut_zero.mpr e
  rw [map_sub,map_mul,sub_eq_zero] at l
  have g := (n.factor no h t d l).resolve_left (cut_not_unit k.left k.right)
  have a := map_dvd (MvPolynomial.map σ) e
  rw [s,map_sub,u,map_mul] at a
  have r0 := (k _).mpr (dvd_trans (dvd_zero _) (show 0∣cut T
     (q-MvPolynomial.map σ p*MvPolynomial.map σ r) by rw [zero_dvd_iff];exact cut_zero.mpr a))
  rw [map_sub,map_mul,z,zero_sub,neg_eq_zero] at r0
  exact cut_not_unit (φ:=ψ.comp (MvPolynomial.map σ)) (T:=T)
    (by rw [RingHom.comp_apply,s,k.left]) ((mul_eq_zero.mp r0).resolve_left b) g

#print axioms Pencil.avoid
end
end Three
