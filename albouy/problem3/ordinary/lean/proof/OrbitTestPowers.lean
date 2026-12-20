import RotationGapFinal

/-! Differentiation reduces the multiplicity along a transverse divisor. -/
namespace Three.OrbitTest
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.FullNormal _root_.Three.AxesPlane RealPhase.Fibre RealPhase.Data.Frame MvPolynomial
variable {E : Type} [Field E] {m : Data} {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ}
  {φ : Phase →+* E} {ψ : R →+* E} {p f : R} {D : R → R}


section
variable [CharZero E] (d : Law D) (z : ∀ q : R, ψ q=0 ↔ p∣q)
    (a : ψ (D p)≠0)
include d z a

lemma step {n : ℕ} (b : p^(n+1)∣f) (c : p^(n+1)∣D f) :
    p^(n+1+1)∣f := by
  have e := (z p).mpr (dvd_refl p)
  have i : p≠0 := by
    intro h
    exact a (by rw [h,d.zero,map_zero])
  obtain ⟨u,rfl⟩ := b
  obtain ⟨v,h⟩ := c
  rw [prodD d,powerD d,pow_succ] at h
  have t : ((n:R)+1)*D p*u+p*D u=p*v := by
    apply mul_left_cancel₀ (pow_ne_zero n i)
    linear_combination h
  have g := congrArg ψ t
  rw [map_add,map_mul,map_mul,map_mul,map_mul,map_add,map_natCast,map_one,
    e,zero_mul,zero_mul,add_zero] at g
  have w := (mul_eq_zero.mp g).resolve_left
    (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n : (n:E)+1≠0) a)
  obtain ⟨q,rfl⟩ := (z u).mp w
  exact ⟨q,by rw [pow_succ p (n+1),mul_assoc]⟩

theorem multiplicity (n : ℕ) (b : ∀ j : ℕ, j≤n → ψ (D^[j] f)=0) :
    p^(n+1)∣f := by
  induction n generalizing f with
  | zero =>
    rw [zero_add,pow_one]
    exact (z f).mp (b 0 le_rfl)
  | succ n ih =>
    apply step d z a
    · exact ih fun j v => b j (v.trans (Nat.le_succ _))
    apply ih
    intro i hi
    exact b (i+1) (Nat.succ_le_succ hi)
end

end
end Three.OrbitTest
