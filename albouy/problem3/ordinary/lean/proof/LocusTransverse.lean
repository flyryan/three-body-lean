import LocusFraction

/-! A simple pole of an inhomogeneous differential equation at a transverse divisor. -/
namespace Three.Locus
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {E : Type*} [Field E] {D : E → E} {S T : Subring E}
  {u v x y f a b c z t : E}


lemma transverse [CharZero E] (d : Law D) (w : Stable S D)
    (a : u∈S) (i : ∀ n : ℕ, ((n:E)+1)⁻¹∈S)
    (s : D u≠0) (v : (D u)⁻¹∈S)
    (k : LogPole.Clears S u x) (l : b∈S) (q : u*(D x-b*x)∈S) : x∈S := by
  obtain ⟨n,g⟩ := k
  induction n with
  | zero => rwa [pow_zero,one_mul] at g
  | succ n ih =>
    have e : ((n:E)+1)*D u*(u^n*x)∈S := by
      rw [show ((n:E)+1)*D u*(u^n*x)=
        D (u^(n+1)*x)-u^n*(u*(D x-b*x))-b*(u^(n+1)*x) by
          rw [prodD d,powerD d,pow_succ];ring]
      exact S.sub_mem (S.sub_mem (w _ g) (S.mul_mem (S.pow_mem a n) q)) (S.mul_mem l g)
    apply ih
    have z : (n:E)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
    simpa only [←mul_assoc,inv_mul_cancel₀ (mul_ne_zero z s),one_mul] using
      S.mul_mem (show (((n:E)+1)*D u)⁻¹∈S by rw [mul_inv];exact S.mul_mem (i n) v) e

theorem residue [CharZero E] (d : Law D) (w : Stable S D)
    (a : u∈S) (i : ∀ n : ℕ, ((n:E)+1)⁻¹∈S)
    (s : D u≠0) (v : (D u)⁻¹∈S)
    (k : LogPole.Clears S u x) (l : b∈S) (q : u*y∈S) (e : D x=y+b*x) : y∈S := by
  have j : x∈S := transverse d w a i s v k l (by rw [e,add_sub_cancel_right];exact q)
  exact (add_sub_cancel_right y (b*x)) ▸ (e ▸ S.sub_mem (w x j) (S.mul_mem l j))

end
end Three.Locus
