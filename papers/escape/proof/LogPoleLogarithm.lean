import LogPoleSaturation

/-! The cofactor numerator belongs to the radical of every preserved denominator ideal. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {R : Type*} [CommRing R] {D : R → R} {u f b c : R}


lemma powers (d : Law D) (u : R) (n : ℕ) :
    u*D (u^n)=(n:R)*D u*u^n := by
  cases n with
  | zero => simp [d.one]
  | succ n => rw [powerD d,Nat.cast_succ,pow_succ];ring

lemma inside (d : Law D) (a : u∣D u) (n : ℕ) (t : u^n∣f) : u^n∣D f := by
  obtain ⟨c,h⟩ := a
  obtain ⟨v,rfl⟩ := t
  cases n with
  | zero => simp
  | succ n =>
    refine ⟨(n+1:R)*c*v+D v,?_⟩
    rw [prodD d,powerD d,h,pow_succ]
    ring

theorem logarithm [IsDomain R] [IsNoetherianRing R] (d : Law D)
    (a : u∣D u) (s : u*D f=b*f) (n : f≠0) : ∃ i : ℕ, u∣b^i := by
  apply contraction n
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨p,h⟩ := inside d a i ih
    obtain ⟨q,k⟩ := ih
    rw [prodD d] at h
    refine ⟨b*p-(↑(2*i):R)*D b*q,?_⟩
    rw [show 2*(i+1)=2*i+2 by omega,pow_add,pow_succ u]
    linear_combination u*b*h - b^(2*i+1)*s - f*u*(powers d b (2*i)) -
      (↑(2*i):R)*u*D b*k

end
end Three.LogPole
