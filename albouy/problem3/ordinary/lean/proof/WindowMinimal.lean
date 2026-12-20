import WindowExact

/-! An independent family requires at least one scalar test per member. -/
namespace Three.Window
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Trace
variable {A B : Type} [CommRing A] [Field B] {D : A → A} {ψ : A →+* B} {J : Ideal A}
  {ι σ : Type} [Fintype ι] [Fintype σ] {n s : ℕ} {f x : A}


variable {g : ℝ →+* A} {F : ι → A}

def separates (g : ℝ →+* A) (F : ι → A) (J : Ideal A) :=
  ∀ u, blend g F u ∈ J → ∀ i, u i=0

lemma direct (d : Law D) (g : ℝ →+* A) (z : ∀ t, D (g t)=0)
    {ψ : A →+* ℝ} (r : ∀ t, ψ (g t)=t) (F : ι → A) (u : ι → ℝ) (n : ℕ) :
    jet D ψ n (blend g F u)=∑ i, u i * jet D ψ n (F i) := by
  unfold jet
  rw [iter_blend d g z,map_sum]
  simp_rw [map_mul,r]

theorem necessary (d : Law D) (z : ∀ t, D (g t)=0)
    {ψ : A →+* ℝ} (r : ∀ t, ψ (g t)=t)
    (h : separates g F J) (ok : sufficient D ψ g F J n) : Fintype.card ι≤n := by
  let v (i : ι) (j : Fin n) := jet D ψ j.val (F i)
  have k : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro u b
    apply h
    apply (ok u).mp
    intro j l
    rw [direct d g z r]
    have t := congrFun b ⟨j,l⟩
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at t
    exact t
  simpa only [Module.finrank_pi,Fintype.card_fin] using k.fintype_card_le_finrank

end
end Three.Window
