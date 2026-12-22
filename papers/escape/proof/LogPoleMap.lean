import LogPolePolynomial

/-! Transport across embeddings. In particular the calculation may take place in an ambient field. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {A L : Type*} [CommRing A] [CommRing L] {S : Subring A}
  {u x y f b : A} {i : A →+* L}


lemma across (i : A →+* L) (a : x∈S) : i x∈S.map i := ⟨_,a,rfl⟩

lemma reflect (h : Function.Injective i) (b : i x∈S.map i) : x∈S := by
  obtain ⟨y,k,e⟩ := b
  exact h e ▸ k

lemma noetherian (i : A →+* L) (S : Subring A) [IsNoetherianRing S] :
    IsNoetherianRing (S.map i) := by
  let g : S →+* S.map i := (i.comp S.subtype).codRestrict _ (fun x => across i x.property)
  exact isNoetherianRing_of_surjective _ _ g (by
    rintro ⟨x,y,k,rfl⟩
    exact ⟨⟨y,k⟩,rfl⟩)

lemma reduced_map (h : Function.Injective i) (r : Reduced S u) :
    Reduced (S.map i) (i u) := by
  rintro _ ⟨x,t,rfl⟩ n ⟨_,⟨y,k,rfl⟩,e⟩
  rw [←map_pow,←map_mul] at e
  obtain ⟨w,b,j⟩ := r t n ⟨y,k,h e⟩
  exact ⟨_,across i b,by rw [←map_mul,j]⟩

lemma map_clear (i : A →+* L) (h : Clears S u x) :
    Clears (S.map i) (i u) (i x) := by
  obtain ⟨k,p⟩ := h
  exact ⟨k,by rw [←map_pow,←map_mul];exact across i p⟩

end
end Three.LogPole
