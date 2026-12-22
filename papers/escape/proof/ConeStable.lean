import ConeSigns

/-! From prime divisors to arbitrary free-stable elements of the cone.
The endomorphism on the quotient is induced by a change of signs. -/
namespace Three
noncomputable section
open MvPolynomial
variable {K : Type} [Field K] {T : Poly K}

def cutEndo {f : Poly K →+* Poly K} (h : f T=T) :
    hypersurface T →+* hypersurface T :=
  Ideal.Quotient.lift _ ((cut T).comp f) (by
    intro x v
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp v
    rw [RingHom.comp_apply,map_mul,h,map_mul,cut_self,zero_mul])

lemma cutEndo_at {f : Poly K →+* Poly K} (h : f T=T) (p : Poly K) :
    cutEndo h (cut T p)=cut T (f p) := rfl

namespace System
variable {R : Type} [Field R] [CharZero K] {M : System R K}

theorem cone_stable (t : Prime M.kin)
    (u : UniqueFactorizationMonoid (hypersurface M.kin)) {p : Poly K}
    (st : cut M.kin p ∣ cut M.kin (M.D p)) {σ : K →+* K} (s : Fixes M.P σ) :
    cut M.kin p ∣ cut M.kin (MvPolynomial.map σ p) := by
  have _i : (Ideal.span {M.kin}).IsPrime := (Ideal.span_singleton_prime t.ne_zero).mpr t
  obtain ⟨D,l⟩ := project_cut M.law (show M.kin∣M.D M.kin by rw [M.stream_kin];exact dvd_zero _)
  let S := cutEndo (M.kinetic_rigid σ s)
  have h (q) (b : Prime q) (e : q∣D q) : q∣S q := by
    obtain ⟨r,rfl⟩ := cut_onto M.kin q
    rw [l.agree] at e
    exact cone_prime_fixed t b e s
  exact stable_map l.law h _ (by rw [l.agree];exact st)

end System
#print axioms System.cone_stable
end
end Three
