import Quadratic
import Line

/-! Both exceptional forms are fixed under coefficient symmetries. An
explicit orthogonal pair of equal nonzero length tests both forms. -/

namespace Three
noncomputable section
open MvPolynomial
variable {K : Type*} [Field K]

structure Velocity (p : V (Poly K)) : Prop where
  degree : ∀ i, (p i).totalDegree ≤ 1
  fixed : ∀ σ : K →+* K, MvPolynomial.map σ ∘ p=p
  onto : ∀ a : V K, ∃ b : Idx → K, eval b ∘ p=a
  at0 : eval 0 ∘ p=0

lemma vel_left : Velocity (left K) where
  degree := by intro i; simp [left]
  fixed := by intro σ;ext i; simp [left]
  onto := by intro a;exact ⟨pack a 0,by funext i;simp [pack,left]⟩
  at0 := by funext i;simp [left]

lemma vel_right : Velocity (right K) where
  degree := by intro i;simp [right]
  fixed := by intro σ;ext i;simp [right]
  onto := by intro a;exact ⟨pack 0 a,by funext i;simp [pack,right]⟩
  at0 := by funext i;simp [right]

lemma vel_sum : Velocity (left K+right K) where
  degree := by
    intro i
    apply (totalDegree_add _ _).trans
    exact max_le (vel_left.degree i) (vel_right.degree i)
  fixed := by intro σ;ext i;simp [left,right]
  onto := by intro a;exact ⟨pack a 0,by funext i;simp [pack,left,right]⟩
  at0 := by funext i;simp [left,right]

lemma deg_dot {p q : V (Poly K)} {m n : ℕ}
    (hp : ∀ i, (p i).totalDegree ≤ m) (hq : ∀ i, (q i).totalDegree ≤ n) :
    (p ⋆₃ q).totalDegree ≤ m+n := by
  have d (i) : (p i*q i).totalDegree ≤ m+n :=
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp i) (hq i))
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le (d 0) (d 1))) (d 2))

lemma Velocity.eadd {p : V (Poly K)} (v : Velocity p) (u w : Idx → K) :
    eval (u+w) ∘ p = eval u ∘ p + eval w ∘ p := by
  funext i
  have h : eval 0 (p i)=0 := congrFun v.at0 i
  simpa only [h,add_zero,Function.comp_apply,Pi.add_apply] using affine_add (v.degree i) u w

lemma Velocity.eneg {p : V (Poly K)} (v : Velocity p) (u : Idx → K) :
    eval (-u) ∘ p = -(eval u ∘ p) := by
  funext i
  have h : eval 0 (p i)=0 := congrFun v.at0 i
  simpa only [h,mul_zero,zero_sub,Function.comp_apply,Pi.neg_apply] using affine_neg (v.degree i) u

lemma equal_perp [CharZero K] {x : V K} {r : K} (rho : r*r=x ⋆₃ x) (nx : x ⋆₃ x≠0) :
    ∃ a b : V K, a ⋆₃ a ≠ 0 ∧ b ⋆₃ b = a ⋆₃ a ∧ a ⋆₃ b=0 ∧ x ⋆₃ a=0 ∧ x ⋆₃ b=0 := by
  have ne : ∃ i : Fin 3, (x ×₃ unit i) ⋆₃ (x ×₃ unit i) ≠ 0 := by
    by_contra! h
    have e : (2:K)*(x ⋆₃ x)=0 := by
      have e0 := h 0
      have e1 := h 1
      have e2 := h 2
      simp [dot3,cross,unit] at e0 e1 e2
      unfold dot3
      linear_combination e0+e1+e2
    exact (mul_ne_zero (by norm_num) nx) e
  obtain ⟨i,hi⟩ := ne
  let z := x ×₃ unit i
  have xz : x ⋆₃ z=0 := by rw [dot_comm];exact cross_dot_l _ _
  refine ⟨r • z,x ×₃ z,?_,?_,?_,?_,?_⟩
  · rw [mul_dot,dot_mul,←mul_assoc,rho]
    exact mul_ne_zero nx hi
  · rw [cross_sq,mul_dot,dot_mul,←mul_assoc,rho,xz];ring
  · rw [mul_dot,dot_comm,cross_dot_r,mul_zero]
  · rw [dot_mul,xz,mul_zero]
  · rw [dot_comm,cross_dot_l]

def discPoly (x : V K) (p : V (Poly K)) :=
  C (x ⋆₃ x)*(p ⋆₃ p)-(coeffs x ⋆₃ p)^2

lemma disc_deg {p : V (Poly K)} (v : Velocity p) (x : V K) :
    (discPoly x p).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  refine max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_pow _ _).trans ?_)
  · rw [totalDegree_C,zero_add]
    exact deg_dot v.degree v.degree
  · have d : ∀ i, (coeffs x i).totalDegree ≤ 0 := by simp [coeffs]
    have a : (coeffs x ⋆₃ p).totalDegree ≤ 1 := deg_dot d v.degree
    omega

lemma map_coeffs {R : Type*} [CommRing R] (φ : Poly K →+* R) (x : V K) :
    φ ∘ coeffs x = (φ.comp C) ∘ x := rfl

lemma eval_disc (p : V (Poly K)) (x : V K) (s : Idx → K) :
    eval s (discPoly x p)=x ⋆₃ x*((eval s ∘ p) ⋆₃ (eval s ∘ p))-(x ⋆₃ (eval s ∘ p))^2 := by
  have h : eval s ∘ coeffs x=x := by funext i;simp [coeffs]
  rw [discPoly,map_sub,map_mul,map_pow,eval_C,map_dot,map_dot,h]

lemma tests [CharZero K] {p : V (Poly K)} (v : Velocity p) {x : V K} {r : K}
    (rho : r*r=x ⋆₃ x) (nx : x ⋆₃ x≠0) :
    ∃ u w k, testDisc (p ⋆₃ p) u w k ∧ testDisc (discPoly x p) u w ((x ⋆₃ x)*k) := by
  obtain ⟨a,b,na,e,ab,xa,xb⟩ := equal_perp rho nx
  obtain ⟨u,eu⟩ := v.onto a
  obtain ⟨w,ew⟩ := v.onto b
  have n (s : V K) : (-s) ⋆₃ (-s) = s ⋆₃ s := by simp [dot3]
  have n' (s : V K) : x ⋆₃ (-s) = -(x ⋆₃ s) := by simp [dot3];ring
  have l : (a+b) ⋆₃ (a+b)=2*(a ⋆₃ a) := by
    rw [add_dot,dot_add,dot_add,dot_comm b a,ab,e];ring
  refine ⟨u,w,_,⟨na,?_,?_,?_,?_,?_,?_⟩,⟨mul_ne_zero nx na,?_,?_,?_,?_,?_,?_⟩⟩ <;>
    simp only [eval_disc,map_dot,v.at0,v.eadd,v.eneg,eu,ew,dot_zero,n,n',
      e,l,dot_add,xa,xb] <;> ring

theorem exceptional [CharZero K] (nr : RealRoot K)
    {p : V (Poly K)} (v : Velocity p) {x : V K} {r : K}
    (rho : r*r=x ⋆₃ x) (nx : x ⋆₃ x≠0)
    {E : Type*} [Field E] (φ : Poly K →+* E) (σ : K →+* K)
    (fixed : σ ∘ x=x)
    {f : Poly K} (ker : ∀ a, φ a=0 ↔ f ∣ a) (moves : φ (MvPolynomial.map σ f)≠0) :
    Good ((φ.comp C) ∘ x) (φ ∘ p) := by
  obtain ⟨u,w,k,a,b⟩ := tests v rho nx
  have e : MvPolynomial.map σ (p ⋆₃ p)=p ⋆₃ p := by rw [map_dot,v.fixed]
  have d : MvPolynomial.map σ (discPoly x p)=discPoly x p := by
    have t : MvPolynomial.map σ ∘ coeffs x=coeffs x := by
      funext i
      change MvPolynomial.map σ (C (x i))=C (x i)
      rw [map_C,show σ (x i)=x i from congrFun fixed i]
    rw [discPoly,map_sub,map_mul,e,map_C,map_dot σ,fixed,map_pow,map_dot (MvPolynomial.map σ) (coeffs x) p,t,v.fixed]
  have nz := unmoved nr a (deg_dot v.degree v.degree) φ σ e ker moves
  have nd := unmoved nr b (disc_deg v x) φ σ d ker moves
  rw [map_dot] at nz
  refine ⟨?_,nz,?_⟩
  · rw [←map_dot]
    exact (map_ne_zero_iff (φ.comp C) (φ.comp C).injective).mpr nx
  · rw [discPoly,map_sub,map_mul,map_pow,map_dot φ p p,map_dot φ (coeffs x) p,map_coeffs] at nd
    intro bad
    apply nd
    rw [←map_dot (φ.comp C) x x, mul_comm ((φ ∘ p) ⋆₃ (φ ∘ p))] at bad
    exact (sub_eq_zero.mpr (sub_eq_zero.mp bad).symm)
#print axioms exceptional
end
end Three
