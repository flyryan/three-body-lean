import IsoCoverValue

/-! The transported derivative is transverse at every pole with nonzero base value. -/
namespace Three.IsoCover
noncomputable section
open IsoResidue IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H : E} {N : ℕ} {c : ℕ → E} {a b h u v r s w : K}


variable (t : LineField.Chart φ D Z δ)
include t

lemma cross (b₀ : read a b u ≠ 0) (d : δ u=0) (j : u≠0) :
    Crossing (place t u).S (gap φ u) D (IsoResidue.along D Z (base φ a b)) := by
  have l:=at_base t j a b
  have e : IsoResidue.along D Z (base φ a b) (gap φ u) = -base φ a b := by
    rw [IsoResidue.along,(fixed_gap t d).1,(fixed_gap t d).2,mul_zero,mul_one,zero_sub]
  refine ⟨(place t u).loc,t.dx,IsoResidue.law t.dx t.dy,t.stableD (prime_X_sub_C u),
    IsoResidue.stable (t.stableD (prime_X_sub_C u)) (t.stableZ (prime_X_sub_C u)) l.reg,(fixed_gap t d).1,?_,?_⟩
  · rw [e]
    exact neg_ne_zero.mpr (l.ne b₀)
  rw [e,inv_neg]
  exact (place t u).S.neg_mem (l.unit b₀)

lemma critical (b₀ : read a b u ≠ 0) (d : δ u=0) (j : u≠0)
    (m : Simple (place t u).S (gap φ u) x)
    (f : Value (place t u) (D (base φ a b)*x) w) :
    IsoResidue.Branch (place t u).S (place t u).u (base φ a b) x D Z := by
  have l:=at_base t j a b
  exact ⟨(place t u).loc,(fixed_gap t d).1,t.stableD (prime_X_sub_C u),t.stableZ (prime_X_sub_C u),l.reg,
    l.ne b₀,l.unit b₀,m,f.reg⟩
end
end Three.IsoCover
