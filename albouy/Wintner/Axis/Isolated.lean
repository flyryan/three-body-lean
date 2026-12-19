module

public import Axis.Coordinates

/-! If only one transverse coordinate vanished, all longitudinal rates would have to agree. -/
@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {D : Derivation ℤ F F}

variable {m b z : Label→F} {i j k l : Label}

namespace Full
variable (u : Full D m b z)
include u


omit [IsStrictOrderedRing F] in
theorem distinct_first (d : All i j k l) (p : Mate m b z i j k l) : b i ≠ 0 := by
  intro h
  have g := u.separate d p
  rw [h,mul_zero,mul_zero,zero_mul] at g
  exact u.axes g.symm

theorem alone (r : Matched D m b z) (l₀ : b l=0)
    (single : ∀ n, n≠l → b n≠0) (n : Label) : D (z l)=D (z n) := by
  by_cases d : l=n
  · rw [d]
  by_contra e
  have x : Moving D b z l n := ⟨by rw [l₀]; exact (single _ (Ne.symm d)).symm,e⟩
  obtain ⟨a,c,f,g|g|g⟩ := r.which x
  · exact u.distinct_first f g l₀
  · exact single c f.il.symm (u.adjacent f g)
  exact single c f.il.symm (u.adjacent f.first g)

theorem at_axis (r : Matched D m b z) (c : Moving D b z i j)
    (d : All i j k l) (p : Mate m b z i j i k) : b i=0 := by
  have z₀ := u.adjacent d p
  have nz (j k : Label) (d : All i j k l)
      (p : Mate m b z i j i k) : b j≠0 := by
    have J := u.average p.1 p.2.1 p.2.2.1 j
    rw [incidence.snd b d.ij,incidence.miss b d.ij.symm d.jk,add_zero,beta] at J
    intro h
    rw [show m j*b j=0 by rw [h,mul_zero], mul_zero] at J
    exact mul_ne_zero u.axes (neg_ne_zero.mpr (inv_ne_zero (sub_ne_zero.mpr p.1))) J
  by_contra s
  have n (x) (t : x≠l) : b x≠0 := by
    rcases d.cases x with rfl|rfl|rfl|rfl
    · exact s
    · exact nz _ _ d p
    · exact nz _ _ d.mid p.exchange
    exact (t rfl).elim
  exact c.2 ((u.alone r z₀ n i).symm.trans (u.alone r z₀ n j))

end Full
end Axis
