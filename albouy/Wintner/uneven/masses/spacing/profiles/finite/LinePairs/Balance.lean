module

public import LineMarks.Relation

@[expose] public section
namespace LinePairs
noncomputable section
open LineRadial LineVary LineBuild LineGrain LineScale LineMarks Finset
variable {K : Type} [Field K] [CharZero K]


/-- The compatibility condition from the three symmetric moment equations,
after eliminating the centered inner products. -/
def balance (p : Params K) :=
  p.b*((p.k-1)*(p.l+(p.k-1)*p.p)-p.n*(p.e-p.p-p.b))+
    p.p*(p.n-p.k+1)*(p.e-p.p-p.b)

/-- This polynomial is strictly positive on positive real arguments. -/
def checkK (k : K) := 5708932476755*k^2 + 14293774712052*k + 4685248315489

structure Admissible (p : Params K) : Prop where
  nonzero : p.n ≠ 0
  live : Live p
  allowed : checkK p.k ≠ 0
  physical : p.a=0 → p.d=0 → Outer p ∧ balance p=0

variable {p : Params K}

omit [CharZero K] in
lemma eliminate {P T u : K} (ne : P≠0)
    (b : p.b=(p.n-p.k+1)*u)
    (q : p.p*P=u*(p.n*P-(p.k-1)*T))
    (l : p.l*P=(p.e-p.p-p.b)*T-(p.k-1)*p.p*P) : balance p=0 := by
  apply mul_right_cancel₀ ne
  rw [zero_mul]
  calc
    balance p * P =
        p.b * (p.k-1) * (p.l*P-(p.e-p.p-p.b)*T+(p.k-1)*p.p*P)
        + (p.e-p.p-p.b)*((p.n-p.k+1)*(p.p*P)-p.b*(p.n*P-(p.k-1)*T)) := by
          unfold balance
          ring1
    _=0 := by rw [l,q,b];ring1

lemma ray (a : low7 p=0) (b : high9 p=0) :
    ∃ g : K,p.b= -2400*g ∧ p.p=105*g ∧ p.e=2062*g := by
  refine ⟨-p.b/2400,by ring1,?_,?_⟩
  · have s : p.p = 105*(-p.b/2400)-1260*low7 p-1176*high9 p := by
      unfold low7 high9
      ring1
    rw [s,a,b]
    ring1
  · have s : p.e = 2062*(-p.b/2400)-5384*low7 p-25872/5*high9 p := by
      unfold low7 high9
      ring1
    rw [s,a,b]
    ring1

lemma last {g : K} (a : p.a=0) (d : p.d=0) (b : p.b= -2400*g)
    (q : p.p=105*g) (e : p.e=2062*g) (h : low8 p=0) :
    p.l=(6833*p.k/14+217/2)*g := by
  have m : p.l=(6833*p.k/14+217/2)*g-300*low8 p := by
    unfold low8
    rw [a,d,b,q,e]
    ring1
  rw [m,h]
  ring1

set_option maxHeartbeats 1500000 in
theorem impossible (r : Admissible p) (a : p.a=0) (d : p.d=0)
    (s : low7 p=0) (t : low8 p=0) (v : low9 p=0) (u : high9 p=0) : False := by
  obtain ⟨g,b,q,e⟩:=ray s u
  obtain ⟨h,l⟩:=r.physical a d
  have nz : g≠0 := by
    intro z
    apply h
    simp only [b,q,e,z,mul_zero,and_self]
  have x := last a d b q e t
  have m : g^2 * checkK p.k =
      (5093333*79027200/7)*g*low9 p + (115462928/15)*balance p := by
    unfold checkK balance low9
    rw [b,q,e,x]
    ring1
  apply mul_ne_zero (pow_ne_zero 2 nz) r.allowed
  rw [m,v,l]
  ring1

#print axioms impossible

end

end LinePairs
