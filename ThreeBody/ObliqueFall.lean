module

public import ThreeBody.ObliqueUniqueness

/-! # Interface for the two initial-value problems leading to a binary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def fallCap (K Tmax : ℝ) := K*Tmax

/-- Only ordinary physical-time quantities enter the common-gap map. -/
structure Fall (P : Track) (s K Tmax : ℝ) : Prop extends Band P s K Tmax where
  binary : P.a P.T = 0
  inward : ∀ t ∈ Ioo 0 P.T, 0 < P.u t
  smallGap : ∀ t ∈ Ioo 0 P.T, P.a t ∈ Ioo (0:ℝ) 1
  lower : ∀ t ∈ Ioo 0 P.T, s * (1 - P.a t) / P.a t ≤ P.u t ^ 2
  spin_decay : ∀ t ∈ Ioo 0 P.T, |P.H t| ≤ fallCap K Tmax * P.ε^3 * P.a t^2
  anti : StrictAntiOn P.a (Icc 0 P.T)
  extend : ∃ C' : ℝ → ℝ, ContinuousOn C' (Icc 0 P.T) ∧ EqOn C' P.C (Ico 0 P.T)

structure Sync (P Q : Track) (F : ℝ → ℝ) : Prop where
  cont : ContinuousOn F (Icc 0 P.T)
  zero : F 0 = 0
  last : F P.T = Q.T
  inside : ∀ t ∈ Ioo 0 P.T, F t ∈ Ioo 0 Q.T
  same : ∀ t ∈ Icc 0 P.T, Q.a (F t) = P.a t
  deriv : ∀ t ∈ Ioo 0 P.T, HasDerivAt F (P.u t / Q.u (F t)) t

lemma Sync.maps {Q : Track} {F : ℝ → ℝ} (h : Sync P Q F) (ht : 0 < Q.T) :
    MapsTo F (Ico 0 P.T) (Ico 0 Q.T) ∧ MapsTo F (Icc 0 P.T) (Icc 0 Q.T) := by
  have hi : MapsTo F (Ico 0 P.T) (Ico 0 Q.T) := by
    intro t hh
    rcases hh.1.eq_or_lt with he|hp
    · rw [← he,h.zero]; exact left_mem_Ico.mpr ht
    exact Ioo_subset_Ico_self (h.inside _ ⟨hp,hh.2⟩)
  refine ⟨hi,?_⟩
  intro t hh
  rcases hh.2.eq_or_lt with he|hp
  · rw [he,h.last]; exact right_mem_Icc.mpr ht.le
  exact Ico_subset_Icc_self (hi ⟨hh.1,hp⟩)

lemma Fall.identity (N : Fall P s K Tmax) : Sync P P id := by
  refine ⟨continuousOn_id,rfl,rfl,fun _ ht => ht,fun _ _ => rfl,?_⟩
  intro t ht
  rw [id_eq,div_self (N.inward _ ht).ne']
  exact hasDerivAt_id' _

end ThreeBody.Release.Oblique
