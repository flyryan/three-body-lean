import OffsetRankFinal

/-! Independence of measurements survives passage to some prime above the equations. -/
namespace Three.Patch
noncomputable section
open MvPolynomial RealPhase RealPhase.Data Filter Topology
variable {n : ℕ} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

theorem prime {A : Type} [CommRing A] {ι : Type}
    {c : ℝ →+* A} {v : ι → A} {J : Ideal A} (a : Radial.Free c J v) :
    ∃ P : Ideal A, P.IsPrime ∧ J ≤ P ∧ Radial.Free c P v := by
  let W : Submonoid A :=
    { carrier := {x | ∃ f : MvPolynomial ι ℝ, f≠0 ∧ eval₂Hom c v f=x}
      one_mem' := ⟨1,one_ne_zero,map_one _⟩
      mul_mem' := by
        rintro _ _ ⟨f,u,rfl⟩ ⟨g,w,rfl⟩
        exact ⟨f*g,mul_ne_zero u w,map_mul _ _ _⟩ }
  have d : Disjoint (J : Set A) (W : Set A) := by
    apply Set.disjoint_left.mpr
    rintro _ j ⟨f,t,rfl⟩
    exact t (a f j)
  obtain ⟨P,p,r,k⟩ := Ideal.exists_le_prime_disjoint J W d
  refine ⟨P,p,r,fun f j => ?_⟩
  by_contra t
  exact Set.disjoint_left.mp k j ⟨f,t,rfl⟩

theorem count {σ : Type} [Fintype σ] {v : Fin n → MvPolynomial σ ℝ}
    {J : Ideal (MvPolynomial σ ℝ)} {k : ℕ} (a : Radial.Free C J v)
    (b : Fintype.card σ ≤ n+k) : J.height ≤ ↑k := by
  obtain ⟨P,p,r,u⟩ := prime a
  exact (Ideal.height_mono r).trans (Radial.bound k p u (by simpa only [Fintype.card_fin]))

end
end Three.Patch
