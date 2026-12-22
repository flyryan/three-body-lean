import ExitPrimitiveMinimum

/-! The time and the primitives are jointly independent over the listed scalars. -/
namespace Three.ExitPrimitive
noncomputable section
open MvPolynomial ExitRate ExitRows ExitLift
variable {E ι : Type} [Field E] [Fintype ι] {s : E} {D W : E → E} {k : ℝ →+* E}
  {f : ι → E} {φ : MvPolynomial ι ℝ →+* E}


theorem distinct (h : Clock k D s) (g : ∀ i,rigid D s (D (f i)))
    (e : separates D s f) (p : Tests ι) (z : read k s f p=0) : p=0 := by
  refine trivial (fun q=>read k s f q=0) ?_ (fun _ u=>gradient h g e u) p z
  intro y q
  rw [constant] at q
  exact (map_eq_zero_iff _ k.injective).mp q

theorem injective (h : Clock k D s) (g : ∀ i,rigid D s (D (f i)))
    (e : separates D s f) : Function.Injective (read k s f) := by
  intro p q u
  apply sub_eq_zero.mp
  exact distinct h g e _ (by rw [map_sub,u,sub_self])

end
end Three.ExitPrimitive
