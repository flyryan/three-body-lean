import IsoResidueLocal

/-! Opposite nonzero critical residues cannot occur with a common cofactor value. -/
namespace Three.IsoResidue
noncomputable section
open LinePole LogPole
variable {E : Type*} [Field E] [CharZero E] {D Z : E → E} {S : Subring E}
  {A F h L X u P Q J R B : E} {N : ℕ} {c : ℕ → E}


open LineValue
variable {K : Type*} [Field K] [CharZero K] {p q : Point K E} {a b : K}

omit [CharZero K] in
theorem one_end (m : Branch p.S p.u A F D Z)
    (d : Law D) (g : h∈p.S) (l : Value p (D L) a) (v : Value p (D A*F) b)
    (r : D R = 2*(A*F*(3*D L+(N:E)*(D A*F)) - (D A*h+D A*F)*Z L - h*D A*L)) :
    3*a+(N:K)*b=0 := by
  have h3 : Value p (3:E) (3:K) := by simpa using p.nat 3
  apply ((h3.mul l).add ((p.nat N).mul v)).unique
  apply Value.small.mpr
  exact ⟨_,m.vanish d g l.reg r,(mul_div_cancel₀ _ p.loc.ne).symm⟩

theorem obstruction (d : Law D) (z : Law Z) (da : Z A=0) (e : D h=0)
    (j : Z h=0) (f : Z F = -F) (w : h+F≠0)
    (r : Recurrence D (along D Z A) (h+F) N c) (k : 0<N)
    (m : Branch p.S p.u A F D Z) (n : Branch q.S q.u A F D Z)
    (hp : h∈p.S) (hq : h∈q.S)
    (vp : Value p (D A*F) b) (vq : Value q (D A*F) (-b)) (nb : b≠0)
    (lp : Value p (cofactor (along D Z A) (h+F) N c) a)
    (lq : Value q (cofactor (along D Z A) (h+F) N c) a) : False := by
  obtain ⟨L,R,x,s⟩ := leading d z da e j f w r k
  rw [←x] at lp lq
  have i := one_end m d hp lp vp s
  have o := one_end n d hq lq vq s
  have t : (N:K)≠0 := by exact_mod_cast k.ne'
  apply mul_ne_zero t nb
  linear_combination (i-o)/2

end
end Three.IsoResidue
