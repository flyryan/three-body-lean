import ChartedControl

/-! The unchanged velocity variables at an ordinary prime and at infinity. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p f : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}


lemma constant_velocity {T : Subring K} {q w : K} {G : UV K →+* F}
    [CharZero F] (a : Branch.Parameter T q)
    (v : ∀ x, LogPole.Clears T q x) (s : w∈T)
    (j : Function.Injective G) (d₀ : Law D)
    (k : ∀ δ, Lift (RingHom.id K) 1 w G D δ → Control T q G δ)
    (m : p≠0) (l : D p=(c u+c e*P.wedge)*p) :
    w*e*P.r∈T ∧ w*e*P.x∈T := by
  have t : Local (RingHom.id K) 1 w q T :=
    ⟨a,one_ne_zero,v,by rw [inv_one];exact immediate T.one_mem,s⟩
  simpa only [RingHom.id_apply,inv_one,mul_one] using cofactor t j d₀ k m l

lemma local_branch {T : Subring K} {q : K}
    (a : Branch.Parameter T q) (v : ∀ x, LogPole.Clears T q x) (r : t*t=ι q) :
    Local ι t (t^6) t (Branch.further a.mem r) := by
  have p := a.lift v r
  exact ⟨p,p.ne,fun x => Branch.lift_clear a.mem r (v x),
    ⟨1,by rw [pow_one,mul_inv_cancel₀ p.ne];exact Subring.one_mem _⟩,Subring.pow_mem _ p.mem 6⟩

lemma sixth (n : t≠0) : t^6*t⁻¹=t^5 := by rw [pow_succ,mul_inv_cancel_right₀ n]

end
end Three.Charted
