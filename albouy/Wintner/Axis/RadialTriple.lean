module

public import Axis.RadialDouble

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {A : Cluster ι B} {R : Rest ι B} {ξ P : E}


namespace Conflict
variable [CharZero E] [IsAlgClosed E]
variable (u : Conflict v A R ξ y P)
include u

theorem skip_five (g : v (A.G v (ξ^2) y) = v y^2) :
    v y^3 ≠ v ξ^5 := by
  intro k
  have z := congrArg (fun x => x^2) k
  rw [←pow_mul,←pow_mul] at z
  rcases u.gap with q|q
  · rw [show (3*2:ℕ)=2*3 by decide, pow_mul,←g,q,←pow_mul] at z
    exact (lower u.r u.pos (by decide : 9<10)).ne z.symm
  have d := pow_le_pow_left₀ zero_le q.2 3
  rw [g,←pow_mul,←pow_mul,show (2*3:ℕ)=3*2 by decide, z] at d
  exact (lower u.r u.pos (by decide : 10<15)).not_ge d

theorem no_triple (a : A.Radial) (b : R.Radial) (p : 0<v y)
    (m : A.m 2=0) (n : A.m 3≠0) (c : R.set.card≤2) : False := by
  obtain ⟨g,d⟩ := u.triple a p m n
  change v (activeCut v A ξ y) = _ at d
  have f : v ξ^5 * v y^2 < v ξ^5 := by
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (pow_small u.s (by decide : 0<2)) (pow_pos u.pos 5)
  have r : v (otherCut v R ξ P)<v ξ^3 := by
    have b₁ : v y^3<v y^2 := next_small u.s p
    have b₂ : v y^2≤v ξ^3 := g ▸ u.G_small
    exact (merge (switch u.discrepancy) d.le).trans_lt
      (max_lt (f.trans (lower u.r u.pos (by decide : 3<5))) (b₁.trans_le b₂))
  have k : P=0 ∧ R.m 0=0 ∧ R.m 1=0 ∧ v (otherCut v R ξ P)=0 := by
    rcases u.possibilities b (by omega) with x|x|x|x|x
    · rw [x] at r
      exact ((by simpa only [pow_one] using lower u.r u.pos (by decide : 1<3) :
        v ξ^3 < v ξ).not_ge r.le).elim
    · exact (r.ne x).elim
    · have z := same_of_error u.discrepancy (f.trans_eq x.symm)
      exact (u.skip_five g (d.symm.trans (z.trans x))).elim
    · omega
    · exact x
  have z := keep u.discrepancy (k.2.2.2.le.trans zero_le)
  rw [d,show (3:ℕ)=2+1 by decide,pow_succ'] at z
  have sy := (mul_le_mul_iff_left₀ (pow_pos p 2)).mp z
  have j : R.der₀=0 := by
    rcases u.gap with q|q
    · have d₁ : v y^2 < v y := by simpa only [pow_one] using next_small (n:=1) u.s p
      rw [g] at q
      exact ((lower u.r u.pos (by decide : 3<5)).not_ge
        (q.symm.le.trans (d₁.le.trans sy))).elim
    exact q.1
  have e := R.cubic_bound (R.last_two b c k.2.1 k.2.2.1 j) b u.h u.tiny u.s.le
  have l := bmul (le_rfl : v ξ≤_) e
  rw [u.identity,k.1,zero_sub,mul_neg,v.map_neg] at d
  rw [map_pow,mul_pow,←pow_mul,←mul_assoc,←pow_succ',d] at l
  have q := mul_lt_mul_of_pos_right (pow_small u.r (by decide : 0<7)) (pow_pos p 3)
  rw [one_mul] at q
  exact q.not_ge l

theorem radial (a : A.Radial) (b : R.Radial) (p : y≠0) : False := by
  have q := v.pos_iff.mpr p
  have c := u.bound
  rcases u.lead with ⟨n,k⟩|⟨n,k,l⟩
  · exact u.no_double a b q k (by omega)
  exact u.no_triple a b q k l (by omega)
end Conflict
end Axis
