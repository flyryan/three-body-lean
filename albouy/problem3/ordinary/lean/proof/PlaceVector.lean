import PlaceFree

/-! Specialization commutes with vector operations and the two relative axes. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E F G : Type} [Field E] [Field F] [Field G]
  {c : ℝ →+* E} {g : ℝ →+* F} {b : ℝ →+* G} {ι : Type}
  {u x : ι → E} {v y : ι → F}


namespace Link
variable (k : Link c g)
def vec (u : ι → E) (v : ι → F) := ∀ j, k.rel (u j) (v j)

lemma nil : k.vec (0:ι → E) 0 := fun _ => k.zero
lemma refl (w : ι → ℝ) : k.vec (c ∘ w) (g ∘ w) := fun _ => k.const _
lemma sum (h : k.vec u v) (l : k.vec x y) : k.vec (u+x) (v+y) :=
  fun j => k.plus (h j) (l j)
lemma difference (h : k.vec u v) (l : k.vec x y) : k.vec (u-x) (v-y) :=
  fun j => k.sub (h j) (l j)
lemma scale {a : E} {b : F} (h : k.rel a b) (l : k.vec x y) : k.vec (a • x) (b • y) :=
  fun j => k.times h (l j)
lemma next (d : Link g b) {z : ι → G} (h : k.vec u v) (r : d.vec v z) :
    (k.comp d).vec u z := fun j => ⟨_,h j,r j⟩
lemma dot {r a : V E} {s b : V F} (h : k.vec r s) (l : k.vec a b) :
    k.rel (r ⋆₃ a) (s ⋆₃ b) :=
  k.plus (k.plus (k.times (h 0) (l 0)) (k.times (h 1) (l 1))) (k.times (h 2) (l 2))

variable {p q : Idx → E} {r s : Idx → F}
lemma axis (a : k.vec p r) (t : Edge) (j) :
    k.vec (Axial.axis t j p) (Axial.axis t j r) := by
  have h : k.vec (B .x p) (B .x r) := fun i => a (.inl i)
  have l : k.vec (B .y p) (B .y r) := fun i => a (.inr i)
  cases j
  · cases t
    · exact h
    · exact l
    exact k.sum h l
  cases t
  · exact k.sum (k.sum h l) l
  · exact k.sum (k.sum h h) l
  exact k.difference h l

lemma weightMap (m : Data) (h : k.vec p r) (l : k.vec q s) :
    k.rel (weight m c p q) (weight m g r s) := by
  have f (t : Edge) (z) : k.rel (c z*(B t p ⋆₃ B t q)) (g z*(B t r ⋆₃ B t s)) :=
    k.times (k.const z) (k.dot (k.axis h t false) (k.axis l t false))
  exact k.plus (k.plus (f .x _) (f .y _)) (f .z _)
end Link

end
end Three.Place
