import SpacePlaceZero

/-! Residue values of regular elements of the ambient field. -/
namespace Three.SpacePlace
noncomputable section
open Three RatioLocal Polynomial LineChart LinePolynomial ZPlane
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E}
  {x₀ y₀ z₀ : IsLocalRing.ResidueField V}


abbrev Base (V : ValuationSubring E) := IsLocalRing.ResidueField V

def Read (V : ValuationSubring E) (x : E) (a : Base V) :=
  ∃ b : V, b.val=x ∧ IsLocalRing.residue V b=a

lemma Read.mem (h : Read V x x₀) : x∈V := by
  obtain ⟨b,rfl,_⟩:=h
  exact b.property

lemma Read.choose (h : x∈V) : ∃ a,Read V x a :=
  ⟨_,⟨x,h⟩,rfl,rfl⟩

lemma Read.unique (h : Read V x x₀) (u : Read V x y₀) : x₀=y₀ := by
  obtain ⟨b,rfl,rfl⟩:=h
  obtain ⟨c,e,rfl⟩:=u
  rw [show c=b from Subtype.ext e]

lemma Read.small (V : ValuationSubring E) {x : E} : Read V x 0 ↔ x∈V.nonunits := by
  change _ ↔ x∈(V.nonunits:Set E)
  rw [←ValuationSubring.image_maximalIdeal]
  constructor
  · rintro ⟨b,rfl,h⟩
    exact ⟨b,(IsLocalRing.residue_eq_zero_iff b).mp h,rfl⟩
  rintro ⟨b,h,rfl⟩
  exact ⟨b,rfl,(IsLocalRing.residue_eq_zero_iff b).mpr h⟩

lemma Read.nil (V : ValuationSubring E) : Read V 0 0 :=
  ⟨0,rfl,map_zero _⟩

lemma Read.one (V : ValuationSubring E) : Read V 1 1 :=
  ⟨1,rfl,map_one _⟩

lemma Read.vanish (h : Read V x x₀) (e : x=0) : x₀=0 :=
  h.unique (e.symm ▸ Read.nil V)

lemma Read.add (h : Read V x x₀) (u : Read V y y₀) : Read V (x+y) (x₀+y₀) := by
  obtain ⟨b,rfl,rfl⟩:=h
  obtain ⟨c,rfl,rfl⟩:=u
  exact ⟨b+c,rfl,map_add _ _ _⟩

lemma Read.sub (h : Read V x x₀) (u : Read V y y₀) : Read V (x-y) (x₀-y₀) := by
  obtain ⟨b,rfl,rfl⟩:=h
  obtain ⟨c,rfl,rfl⟩:=u
  exact ⟨b-c,rfl,map_sub _ _ _⟩

lemma Read.mul (h : Read V x x₀) (u : Read V y y₀) : Read V (x*y) (x₀*y₀) := by
  obtain ⟨b,rfl,rfl⟩:=h
  obtain ⟨c,rfl,rfl⟩:=u
  exact ⟨b*c,rfl,map_mul _ _ _⟩

lemma Read.inv (h : Read V x x₀) (n : x₀≠0) : Read V x⁻¹ x₀⁻¹ := by
  have l : x∉V.nonunits:=fun a=>n (h.unique ((Read.small V).mpr a))
  rw [ValuationSubring.mem_nonunits_iff_or,not_or,not_not] at l
  obtain ⟨b,u⟩:=Read.choose l.2
  have t:=h.mul u
  rw [mul_inv_cancel₀ l.1] at t
  rw [inv_eq_of_mul_eq_one_right (t.unique (Read.one V))]
  exact u

end
end Three.SpacePlace
