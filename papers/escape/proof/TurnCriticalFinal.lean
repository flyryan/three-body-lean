import TurnCriticalTwice

/-! A single critical point excludes any nonzero angularly constant scale correction. -/
namespace Three.TurnCritical
noncomputable section
open LogPole LinePole IsoResidue
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {D Z : E → E}
  {u A H U L P Q B x y w : E} {N : ℕ} {c : ℕ → E}


open LineValue
variable {K : Type*} [Field K] [CharZero K] {p : Point K E} {a b : K}
variable (m : End p.S p.u A H U D Z)
include m

theorem End.force (d : Law D) (z : Law Z) (i : Z p.u=0) (f : Z (D A)=0)
    (q : IsoResidue.along D Z A H = -D U)
    (r : Recurrence D (IsoResidue.along D Z A) H N c) (n : 0<N)
    (t : Value p (D A*H) a) (x : a≠0) (g : Z (last D Z A N c)=D A*p.i b) : b=0 := by
  have h:=m.critical_scale z i f (m.bound d z i q r n) g
  have h3 : Value p (3:E) (3:K) := by simpa using p.nat 3
  have j:=((h3.mul t).mul (p.const b)).unique (Value.small.mpr h)
  exact (mul_eq_zero.mp j).resolve_left (mul_ne_zero (by norm_num) x)

omit [CharZero K] in
theorem End.reading (d : Law D) (z : Law Z) (i : Z p.u=0)
    (q : IsoResidue.along D Z A H = -D U)
    (r : Recurrence D (IsoResidue.along D Z A) H N c) (n : 0<N)
    (t : Value p (D A*H) a) (v : Value p (H*last D Z A N c) b) :
    3*b+(N:K)*a=0 := by
  have h:=(m.twice z i (m.bound d z i q r n)).1
  have h3 : Value p (3:E) (3:K) := by simpa using p.nat 3
  apply ((h3.mul v).add ((p.nat N).mul t)).unique
  apply Value.small.mpr
  convert h using 1
  ring

end
end Three.TurnCritical
