import PlaneField

/-! The generic free line has three independent distance signs.
Every reversal preserves the polynomial ring. -/
namespace Three.ZPlane.Body.PlanarChart
noncomputable section
open Polynomial SquareClasses
variable {K E : Type*} [Field K] [Field E] [CharZero K]
  {S : Subring K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
  (h : P.PlanarChart S φ q)
include h

lemma clear : (P.map (φ.comp C)).Clear (φ X) :=
  (Avoid.injective (RingHom.id K) h.inj).clear h.model ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩

lemma ray : (P.map (φ.comp C)).Ray (φ X) q.stream := by
  obtain ⟨D,d,e⟩ := h.flow
  exact d.ray h.model q.law (fun x => (e x).symm)

lemma gen : generated (track q.law).ratios (P.map (φ.comp C)).ρ := by
  intro T sub r f
  let j := φ.comp C
  let L := T.comap j
  have b : S ≤ L := by
    intro x u
    exact sub ((track q.law).fixed_ratio (x:=j x) (q.still (h.base _ u)))
  obtain ⟨x,y,z,w⟩ := h.ray.positions
  have inc : P.Inside S L := ⟨b,sub x,sub y,sub z,sub w,comap_field f j⟩
  exact h.toParameter.generate f (sub ((track q.law).fixed_ratio (x:=φ X) h.ray.dz))
    (h.model.generate _ inc r)

lemma closed (σ : E →+* E) (fix : ∀ x∈(track q.law).ratios, σ x=x)
    (s : ∀ i, σ ((P.map (φ.comp C)).ρ i)=(P.map (φ.comp C)).ρ i ∨
      σ ((P.map (φ.comp C)).ρ i)= -(P.map (φ.comp C)).ρ i) :
    ∀ x∈φ.range, σ x∈φ.range := by
  let j := φ.comp C
  let L := j.range.comap (σ.comp j)
  have u (x) (r : j x∈(track q.law).ratios) : x∈L := ⟨x,(fix _ r).symm⟩
  have b : S ≤ L := fun x m =>
    u x ((track q.law).fixed_ratio (x:=j x) (q.still (h.base _ m)))
  obtain ⟨x,y,z,w⟩ := h.ray.positions
  have inc : P.Inside S L :=
    ⟨b,u _ x,u _ y,u _ z,u _ w,comap_field (field_image j) (σ.comp j)⟩
  have roots (i) : P.ρ i∈L := by
    rcases s i with e|e
    · exact ⟨_,e.symm⟩
    · exact ⟨-P.ρ i,(map_neg j _).trans e.symm⟩
  have a (x) : σ (φ (C x))∈φ.range := by
    obtain ⟨v,m⟩ := h.model.generate L inc roots x
    exact ⟨C v,m⟩
  have c : σ (φ X)=φ X := fix _ ((track q.law).fixed_ratio (x:=φ X) h.ray.dz)
  rintro _ ⟨p,rfl⟩
  induction p using Polynomial.induction_on' with
  | add p q i j => rw [map_add,map_add];exact φ.range.add_mem i j
  | monomial n a' =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,c]
    exact φ.range.mul_mem (a _) (φ.range.pow_mem ⟨_,rfl⟩ _)

lemma action [CharZero E] : Nonempty (Action φ q.stream q.t (P.map (φ.comp C)).ρ) := by
  have c := h.ray.cuts (h.model.good.map (φ.comp C)) h.clear
  exact action_exists q.law h.gen c (by norm_num [Coordinates.t,q.along])
    h.mt h.stream h.closed

end
end Three.ZPlane.Body.PlanarChart
