import PlanarGapRadial

/-! All stable polynomials in the two-velocity ring at arbitrary constant angular difference. -/
namespace Three.PlanarGap
noncomputable section
open ZPlane ZPlane.Body Polynomial Parity ZPlane.UV
variable {k K : Type*} [Field k] [Field K] [CharZero K]
    {P : Body K} {ι : k →+* K} {D : UV K → UV K} {w : K}
    (M : P.Model ι.range) (d : Charted.Newton P ι.range w D)
include M d


theorem restrict_line
    {p : UV K} (st : p∣D p) (nz : UV.radial P.x P.r p≠0) : p=c (initial p) := by
  let E := FractionRing K[X]
  let φ := algebraMap K[X] E
  let : CharZero E := ⟨by
    intro m n e
    have g : (φ.comp C) (m:K)=(φ.comp C) (n:K) := by rw [map_natCast,map_natCast,e]
    exact Nat.cast_injective (R:=K) ((φ.comp C).injective g)⟩
  obtain ⟨q,h⟩ := M.chart (fraction_parameter K)
  exact in_chart h d st nz

theorem polynomials (p : UV K) :
    p∣D p ↔ ∃ (b : K) (m : ℕ), p=c b*P.wedge^m := by
  have r : P.wedge∣D P.wedge := ⟨_,d.dL⟩
  constructor
  · intro st
    by_cases n : p=0
    · exact ⟨0,0,by simp [n]⟩
    induction z : (polar p).natDegree using Nat.strong_induction_on generalizing p with
    | ind k ih =>
      by_cases e : UV.radial P.x P.r p=0
      · obtain ⟨a,eq⟩ := M.good.wedge_dvd e
        subst p
        have h := stable_rest d.law M.good.wedge_ne r st
        have u := right_ne_zero_of_mul n
        rw [map_mul,natDegree_mul ((map_ne_zero_iff _ polar_inj).mpr M.good.wedge_ne)
          ((map_ne_zero_iff _ polar_inj).mpr u),M.good.polar_degree] at z
        obtain ⟨b,m,w⟩ := ih (polar a).natDegree (by omega) a h u rfl
        exact ⟨b,m+1,by rw [w,pow_succ];ring⟩
      · exact ⟨initial p,0,by rw [pow_zero,mul_one];exact restrict_line M d st e⟩
  rintro ⟨b,m,rfl⟩
  have u : c b∣D (c b) := by
    by_cases e : b=0
    · rw [e,map_zero,d.law.zero]
    · refine ⟨c b⁻¹*D (c b),?_⟩
      rw [←mul_assoc,←map_mul,mul_inv_cancel₀ e,map_one,one_mul]
  have mult {p f : UV K} (a : p∣D p) (b : f∣D f) : p*f∣D (p*f) := by
    rw [prodD d.law]
    exact dvd_add (mul_dvd_mul a (dvd_refl _)) (mul_dvd_mul (dvd_refl _) b)
  apply mult u
  induction m with
  | zero => rw [pow_zero];exact one_dvd _
  | succ m ih => rw [pow_succ];exact mult ih r


end
end Three.PlanarGap
