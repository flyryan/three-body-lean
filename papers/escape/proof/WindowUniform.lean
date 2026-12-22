import WindowMinimal

/-! Noetherian stabilization gives a common bound even at exceptional launches. -/
namespace Three.Window
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Trace
variable {A B : Type} [CommRing A] [Field B] {D : A → A} {ψ : A →+* B} {J : Ideal A}
  {ι σ : Type} [Fintype ι] [Fintype σ] {n s : ℕ} {f x : A}


omit [Fintype ι] in
def chain (D : A → A) (F : ι → A) : ℕ →o Submodule A (ι → A) where
  toFun n := Submodule.span A ((fun j i => D^[j] (F i)) '' Set.Iio n)
  monotone' := by
    intro n s h
    exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

def nullspace (ψ : A →+* B) (b : ι → A) : Submodule A (ι → A) where
  carrier := {v | ψ (∑ i, b i * v i)=0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change ψ (∑ i, b i * (v+w) i)=0
    simp_rw [Pi.add_apply,mul_add,Finset.sum_add_distrib,map_add]
    rw [show ψ (∑ i, b i*w i)=0 from hw,add_zero]
    exact hv
  smul_mem' := by
    intro r v hv
    change ψ (∑ i, b i * (r • v) i)=0
    simp_rw [Pi.smul_apply,smul_eq_mul,mul_left_comm _ r,←Finset.mul_sum,map_mul]
    exact mul_eq_zero_of_right _ hv

theorem uniform [IsNoetherianRing A] (d : Law D) (g : ℝ →+* A) (z : ∀ t, D (g t)=0)
    (F : ι → A) :
    ∃ n, ∀ ψ : A →+* B, sufficient D ψ g F (core d (RingHom.ker ψ)) n := by
  obtain ⟨n,e⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A (ι → A)) (chain D F)
  refine ⟨n,?_⟩
  intro ψ u
  constructor
  · intro k j
    have c : chain D F n ≤ nullspace ψ (g ∘ u) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,l,rfl⟩
      have h := k t l
      rw [jet,iter_blend d g z] at h
      exact h
    have b : (fun i => D^[j] (F i))∈chain D F n := by
      rw [e (n+j+1) (by omega)]
      apply Submodule.subset_span
      exact ⟨j,show j<n+j+1 by omega,rfl⟩
    change ψ (D^[j] (blend g F u))=0
    rw [iter_blend d g z]
    exact c b
  exact fun h i _ => h i

end
end Three.Window
