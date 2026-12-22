import LogPoleLogarithm

/-! Restriction to an invariant subring, with coefficients in the ambient domain. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {A : Type*} [CommRing A] [IsDomain A] {D : A → A} {S T : Subring A}
  {u v x y f a b c z t : A}


def Stable (S : Subring A) (D : A → A) : Prop := ∀ x∈S, D x∈S

omit [IsDomain A] in
def cut (w : Stable S D) (x : S) : S := ⟨D x,w _ x.property⟩

omit [IsDomain A] in
lemma cut_law (d : Law D) (w : Stable S D) : Law (cut w) := by
  constructor
  · exact fun x y => Subtype.ext (d.add _ _)
  exact fun x y => Subtype.ext (prodD d _ _)

omit [IsDomain A] in
def Multiple (S : Subring A) (u b : A) : Prop := ∃ x∈S, b=u*x

omit [IsDomain A] in
lemma multiple_iff {x y : S} : Multiple S x y ↔ x∣y := by
  constructor
  · rintro ⟨z,k,e⟩
    exact ⟨⟨z,k⟩,Subtype.ext e⟩
  rintro ⟨s,rfl⟩
  exact ⟨_,s.property,rfl⟩

theorem log_sub [IsNoetherianRing S] (d : Law D) (w : Stable S D)
    (a : u∈S) (h : Multiple S u (D u)) (k : f∈S) (l : b∈S)
    (e : u*D f=b*f) (n : f≠0) :
    ∃ j : ℕ, Multiple S u (b^j) := by
  let x : S := ⟨u,a⟩
  let y : S := ⟨f,k⟩
  let z : S := ⟨b,l⟩
  obtain ⟨j,q⟩ := logarithm (cut_law d w) (u:=x) (b:=z) (f:=y) (multiple_iff.mp h)
    (Subtype.ext e) (fun e => n (congrArg Subtype.val e))
  exact ⟨j,multiple_iff.mpr q⟩

end
end Three.LogPole
