import PlaneMeet

/-! A moved irreducible factor cannot be a linear special position
or a meeting polynomial. -/
namespace Three.ZPlane.Body
noncomputable section
open Polynomial
variable {K E : Type*} [Field K] [Field E] {P : Body K} {S : Subring K}
  {σ : K →+* K} {φ : K[X] →+* E}

def Avoid (σ : K →+* K) (φ : K[X] →+* E) : Prop :=
  ∀ p : K[X], Prime p → Polynomial.map σ p=p → φ p≠0

lemma Avoid.moved {p : K[X]} (h : Prime p) (ker : ∀ r, φ r=0 ↔ p∣r)
    (bad : ¬p∣Polynomial.map σ p) : Avoid σ φ := by
  intro f pr fixed e
  have d := (ker f).mp e
  have v := Polynomial.map_dvd σ (h.irreducible.dvd_symm pr.irreducible d)
  rw [fixed] at v
  exact bad (d.trans v)

lemma Avoid.injective (σ : K →+* K) (h : Function.Injective φ) : Avoid σ φ :=
  fun _ hp _ => (map_ne_zero_iff φ h).mpr hp.ne_zero

lemma Avoid.affine (w : Avoid σ φ) {a b : K} (ha : σ a=a) (hb : σ b=b)
    (n : a=0 → b≠0) : (φ.comp C) a+(φ.comp C) b*φ X≠0 := by
  intro e
  by_cases z : b=0
  · rw [z,map_zero,zero_mul,add_zero] at e
    exact n ((map_eq_zero_iff _ (φ.comp C).injective).mp e) z
  apply w _ (prime_X_sub_C (-a/b)) (by rw [Polynomial.map_sub,map_X,map_C,map_div₀,map_neg,ha,hb])
  rw [map_sub,←RingHom.comp_apply,map_div₀,map_neg,sub_eq_zero]
  exact (eq_div_iff ((map_ne_zero_iff _ (φ.comp C).injective).mpr z)).mpr
    (by linear_combination e)

structure Fixed (P : Body K) (S : Subring K) (σ : K →+* K) : Prop where
  base : ∀ x∈S, σ x=x
  x : σ P.x=P.x
  r : σ P.r=P.r
  y : σ P.y=P.y
  d : σ P.d=P.d

structure Clear (P : Body K) (z : K) : Prop where
  nt : P.t z≠0
  ns : P.s z≠0
  nl : ∀ i, P.l z i≠0
  nm : ∀ i, P.m z i≠0
  gap : ∀ i j, P.collision z i j≠0

lemma Fixed.meet (M : P.Model S) (f : P.Fixed S σ) (i j : Fin 3) :
    Polynomial.map σ (P.meet i j)=P.meet i j := by
  rw [meet_map]
  simp only [Body.meet,A,B,C₀,ξ,η,Body.map,Function.comp_apply,
    f.x,f.r,f.y,f.d,fun i => f.base _ (M.a i),fun i => f.base _ (M.b i)]

lemma Avoid.clear [CharZero K] (M : P.Model S) (f : P.Fixed S σ) (w : Avoid σ φ) :
    (P.map (φ.comp C)).Clear (φ X) := by
  constructor
  · have u := w.affine f.r (by rw [map_neg,f.x] : σ (-P.x)= -P.x)
      (fun _ => neg_ne_zero.mpr M.good.xx)
    simpa only [t,Body.map,map_neg,neg_mul,sub_eq_add_neg,mul_comm (φ X)] using u
  · simpa only [s,Body.map,mul_comm (φ X)] using w.affine f.y f.d (fun _ => M.good.dd)
  · intro i
    exact w.affine (f.base _ (M.a i)) (f.base _ (M.b i))
      (fun e b => M.dot i i (by simp [dot,e,b]))
  · intro i
    have u := w.affine (f.base _ (M.b i)) (by rw [map_neg,f.base _ (M.a i)] :
        σ (-P.a i)= -P.a i)
      (fun e => neg_ne_zero.mpr (fun a => M.dot i i (by simp [dot,e,a])))
    simpa only [m,Body.map,Function.comp_apply,map_neg,neg_mul,sub_eq_add_neg] using u
  intro i j
  rw [←meet_eval]
  exact w _ (M.meet_prime i j) (f.meet M i j)

lemma Fixed.sq (M : P.Model S) (f : P.Fixed S σ) (i : Fin 3) :
    σ (P.ρ i)*σ (P.ρ i)=P.q i := by
  rw [←map_mul,←q,M.sq]
  simp only [ξ,η,map_add,map_mul,f.x,f.r,f.y,f.d,f.base _ (M.a i),f.base _ (M.b i)]

end
end Three.ZPlane.Body
