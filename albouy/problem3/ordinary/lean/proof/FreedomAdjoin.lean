import FreedomBoundary

/-! A subring of the velocity ring, already disjoint from a prime,
can be enlarged at every strict step down a prime chain. -/
namespace Three.RealPhase.Data.Freedom.Across
noncomputable section
open Polynomial
variable {E B : Type} [Field E] [CommRing B] [IsDomain B] [CharZero B]
  {Z : E → E} {S : Subring (Poly B)} {φ : Poly B →+* E}

def more (S : Subring (Poly B)) (u : Poly B) : Subring (Poly B) :=
  (eval₂RingHom S.subtype u).range

omit [IsDomain B] [CharZero B] in
lemma next_le (u : Poly B) : S ≤ more S u := by
  intro x h
  exact ⟨C ⟨x,h⟩,eval₂_C _ _⟩

omit [IsDomain B] [CharZero B] in
lemma mem_next (u : Poly B) : u∈more S u := ⟨X,eval₂_X _ _⟩

lemma add_free (g : ∀ x∈S, x∈RingHom.ker φ → x=0)
    (d : Law Z) (b : ∀ a∈S, Z (φ a)=0) {u : Poly B} (n : Z (φ u)≠0) :
    ∀ a∈more S u, a∈RingHom.ker φ → a=0 := by
  have i : Function.Injective (φ.comp S.subtype) := by
    intro x y e
    apply Subtype.ext
    exact sub_eq_zero.mp (g _ (S.sub_mem x.property y.property) (by
      rw [RingHom.mem_ker,map_sub];exact sub_eq_zero.mpr e))
  rintro _ ⟨p,rfl⟩ h
  change φ (eval₂ S.subtype u p)=0 at h
  rw [hom_eval₂] at h
  have t := Fibre.free_eval i d (fun a => b _ a.property) n p h
  rw [t,map_zero]

end
end Three.RealPhase.Data.Freedom.Across
