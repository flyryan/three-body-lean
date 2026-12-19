module

public import Axis.Compare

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

theorem no_double (a : A.Radial) (b : R.Radial) (p : 0<v y) (n : A.m 2≠0)
    (c : R.set.card≤3) : False := by
  obtain ⟨g,d⟩ := u.double a p n
  have k : v (otherCut v R ξ P) = v y^2 := by
    change v (activeCut v A ξ y) = _ at d
    refine (same_of_error (switch u.discrepancy) ?_).trans d
    rw [d]
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right (pow_small u.r (by decide : 0<5)) (pow_pos p 2)
  have m : v y ^ 2 ≤ v ξ ^ 6 := by
    have z := pow_le_pow_left₀ zero_le (g ▸ u.G_small : v y≤v ξ^3) 2
    rwa [←pow_mul] at z
  have w := u.possibilities b c
  rw [k] at w
  have z : v y ^ 2 = v ξ ^ 7 := by
    rcases w with x|x|x|x|x
    · rw [x] at m
      exact ((by simpa only [pow_one] using lower u.r u.pos (by decide : 1<6) :
        v ξ^6 < v ξ).not_ge m).elim
    · rw [x] at m; exact ((lower u.r u.pos (by decide : 3<6)).not_ge m).elim
    · rw [x] at m; exact ((lower u.r u.pos (by decide : 5<6)).not_ge m).elim
    · exact x.2
    · exact ((pow_pos p 2).ne' x.2.2.2).elim
  rw [z] at m
  rcases u.gap with q|q
  · rw [←g,q,←pow_mul] at z
    exact (lower u.r u.pos (by decide : 6<7)).ne z.symm
  · have f := pow_le_pow_left₀ zero_le q.2 2
    rw [g,z,←pow_mul] at f
    exact (lower u.r u.pos (by decide : 7<10)).not_ge f

end Conflict
end Axis
