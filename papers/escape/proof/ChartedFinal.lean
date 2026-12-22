import ChartedUnits

/-! The scaled chart at a simple binary divisor. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p f : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}


theorem divide_velocity {T : Subring K} {q : K}
    [CharZero F] (a : Branch.Parameter T q) (v : ∀ x, LogPole.Clears T q x)
    (r : t*t=ι q) (j : Function.Injective g) (d₀ : Law D)
    (k : ∀ δ, Lift ι t (t^6) g D δ → Control (Branch.further a.mem r) t g δ)
    (m : p≠0) (l : D p=(c u+c e*P.wedge)*p) :
    q*q*e*P.r∈T ∧ q*q*e*P.x∈T := by
  have w := local_branch a v r
  obtain ⟨s,i⟩ := cofactor w j d₀ k m l
  rw [sixth w.bn,mul_assoc,←map_mul] at s i
  rw [mul_assoc (q*q) e,mul_assoc (q*q) e]
  exact ⟨Branch.fifth a v r s,Branch.fifth a v r i⟩

lemma extract {T : Subring K} {w : K} (k : w*P.r∈T ∧ w*P.x∈T)
    (l : (P.r≠0 ∧ P.r⁻¹∈T) ∨ (P.x≠0 ∧ P.x⁻¹∈T)) : w∈T := by
  rcases l with ⟨n,h⟩|⟨n,h⟩
  · simpa only [mul_inv_cancel_right₀ n] using T.mul_mem k.1 h
  · simpa only [mul_inv_cancel_right₀ n] using T.mul_mem k.2 h

end
end Three.Charted
