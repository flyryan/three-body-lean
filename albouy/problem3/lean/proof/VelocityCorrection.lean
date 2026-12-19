import VelocityMultiplier

/-! Dividing by the right power of the determinant is a coefficient
identity. This is the reason both regularity assumptions in the
obstruction permit powers of t in the denominator. -/
namespace Three.ZPlane
noncomputable section
open Polynomial UV
variable {E : Type*} [Field E] {D L : E → E}

lemma nat_fixed (d : Law D) (n : ℕ) : D (n:E)=0 := by
  induction n with
  | zero => rw [Nat.cast_zero,d.zero]
  | succ n e => rw [Nat.cast_succ,d.add,e,d.one,add_zero]

lemma power_rate (d : Law D) {x a : E} (k : D x=a*x) (n : ℕ) :
    D (x^n)=(n:E)*a*x^n := by
  induction n with
  | zero => rw [pow_zero,d.one,Nat.cast_zero,zero_mul,zero_mul]
  | succ n e => rw [pow_succ,prodD d,e,k,Nat.cast_succ];ring

lemma correct (d : Law D) (l : Law L) {t ν a g k : E} {m : ℕ} {n : E}
    (nt : t≠0) (dt : D t=0) (lt : L t=a*t) (dg : D g=0)
    (eq : t^2*D k=n*ν*g-L g+(m:E)*(2*a-ν)*g) :
    D (g/t^(2*m))=0 ∧
    t^2*D (k/t^(2*m))=(n-m)*ν*(g/t^(2*m))-L (g/t^(2*m)) := by
  let A := t^(2*m)
  have u : A≠0 := pow_ne_zero _ nt
  have v : D A=0 := by
    rw [show A=t^(2*m) from rfl,power_rate d (a:=0) (by rw [dt,zero_mul]),mul_zero,zero_mul]
  have w : L A=(2*(m:E))*a*A := by simpa [A] using power_rate l lt (2*m)
  have i := congrArg D (div_mul_cancel₀ g u)
  have j := congrArg D (div_mul_cancel₀ k u)
  have z := congrArg L (div_mul_cancel₀ g u)
  rw [prodD d,v,mul_zero,add_zero,dg] at i
  rw [prodD d,v,mul_zero,add_zero] at j
  rw [prodD l,w] at z
  refine ⟨(mul_eq_zero.mp i).resolve_right u,?_⟩
  apply mul_right_cancel₀ u
  rw [mul_assoc, j,eq,sub_mul,mul_assoc ((n-m)*ν),div_mul_cancel₀ _ u]
  have b := div_mul_cancel₀ g u
  linear_combination z-2*m*a*b

namespace Body
variable (Q : Body E) (q : Coordinates E)

lemma spin_middle {p : E[X]} {m : ℕ} {a : E} (eq : Q.spin q p=C a*p) :
    q.t^2*q.stream (p.coeff m)=((m: E)+2)*Q.rate q*p.coeff (m+2)-
      Q.lower q (p.coeff (m+2))+a*p.coeff (m+2) := by
  have z := Q.spin_coeff q p m
  rw [eq,coeff_C_mul] at z
  linear_combination -z

lemma spin_lead {p : E[X]} {a : E} (nt : q.t≠0) (eq : Q.spin q p=C a*p) :
    q.stream p.leadingCoeff=0 := by
  have z := Q.top_coeff q p
  rw [eq,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
    (by omega : p.natDegree < p.natDegree+2),mul_zero] at z
  exact (mul_eq_zero.mp z.symm).resolve_left (pow_ne_zero _ nt)

lemma PlanarChart.torque {K : Type*} [Field K] {S : Subring K} {P : Body K}
    {φ : K[X] →+* E} {q : Coordinates E} (h : P.PlanarChart S φ q) :
    let W := P.map (φ.comp C)
    (φ.comp C) P.torque=2*(q.c*W.bend q)-W.rate q := by
  dsimp only
  rw [Body.torque,map_sub,map_mul,map_mul,lift_fx,lift_fr,rate,bend,
    RingHom.comp_apply,RingHom.comp_apply,h.x,h.r]
  ring
end Body
end
end Three.ZPlane
