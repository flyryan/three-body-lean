import LineResidueFinal

/-! Three linear divisors in the rational kinetic coordinates -/
namespace Three.LineTriple
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b : K} {H P L : E} {N : ℕ} {c : ℕ → E}


structure Ray (K : Type*) where
  a : K
  r : K

structure Ray.Fixed (δ : K → K) (A : Ray K) : Prop where
  slope : A.a ≠ 0
  weight : A.r ≠ 0
  da : δ A.a = 0
  dr : δ A.r = 0

structure Good (δ : K → K) (z b : K) (A B F : Ray K) : Prop where
  dz : δ z = 1
  db : δ b = 0
  left : A.Fixed δ
  mid : B.Fixed δ
  right : F.Fixed δ
  lm : A.a ≠ B.a
  mr : B.a ≠ F.a
  rl : F.a ≠ A.a

omit [CharZero K] in
theorem Good.next {A B F : Ray K} (g : Good δ z b A B F) : Good δ z b B F A :=
  ⟨g.dz,g.db,g.mid,g.right,g.left,g.mr,g.rl,g.lm⟩

def Ray.u (A : Ray K) (φ : K[X] →+* E) (z : K) : E := φ (X-C (A.a*z))
def Ray.part (A : Ray K) (φ : K[X] →+* E) (z : K) : E := φ (C A.r)*(A.u φ z)⁻¹
def Ray.link (A : Ray K) (φ : K[X] →+* E) (z : K) : E := φ (C A.a)*A.part φ z
def force (φ : K[X] →+* E) (z b : K) (A B F : Ray K) : E :=
  φ (C b) + A.part φ z + B.part φ z + F.part φ z
def sum (φ : K[X] →+* E) (z : K) (A B F : Ray K) : E :=
  A.link φ z + B.link φ z + F.link φ z

def ringAt (φ : K[X] →+* E) (z : K) (A : Ray K) : Subring E :=
  atPrime φ (prime_X_sub_C (A.a*z))

end
end Three.LineTriple
