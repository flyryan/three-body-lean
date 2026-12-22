import BoundaryFocusFinal

/-! A single nontrivial nearest-point inequality gives an interval of valid centers. -/
namespace Three.BoundaryRoot
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap SamplePoint BoundaryFocus
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


def exposed (S : Set ℝ) (y : ℝ) :=
  y∈closure S ∧ ∃ c : ℝ,c≠y ∧ ∀ w∈S,(y-c)^2≤(w-c)^2

variable {S : Set ℝ} {y : ℝ}

lemma move {c t : ℝ} (g : ∀ w∈S,(y-c)^2≤(w-c)^2)
    (a : t∈Ioo (0:ℝ) (1/2)) : controls S y (y+t*(c-y)) := by
  intro w k
  have u := mul_nonneg a.1.le (sub_nonneg.mpr (g w k))
  have v := mul_nonneg (sub_nonneg.mpr a.2.le) (sq_nonneg (w-y))
  linarith only [u,v]

lemma many (h : exposed S y) : {x | controls S y x}.Infinite := by
  obtain ⟨_,c,d,g⟩:=h
  let f : ℝ→ℝ := fun t=>y+t*(c-y)
  have i : Function.Injective f :=
    fun _ _ e=>mul_right_cancel₀ (sub_ne_zero.mpr d) (add_left_cancel e)
  apply ((Set.Ioo_infinite (show (0:ℝ)<1/2 by norm_num)).image i.injOn (f:=f)).mono
  rintro _ ⟨t,a,rfl⟩
  exact move g a

end
end Three.BoundaryRoot
