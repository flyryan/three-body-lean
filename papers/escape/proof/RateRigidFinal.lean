import RateRigidMinimum

/-! Pointwise alternatives on any set between a plane slice and the full level. The normal zero encodes the unrestricted level. -/
namespace Three.RateRigid
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap RateFibre
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot}


lemma singleton (h : instant q u) (k : S ⊆ m.shell E ℓ) (b : (q,u)∈S) :
    {v : Triple | (q,v)∈S}={u} := by
  have a:=k b
  ext v
  refine ⟨fun r=>?_,fun r=>by rw [show v=u from r];exact b⟩
  have c:=k r
  change v=u
  by_contra y
  have w:=minimum h a.1.2.2 c.1.2.2 (c.2.2.trans a.2.2.symm) y
  have t : m.energy q u=m.energy q v:=a.2.1.trans c.2.1.symm
  exact w.ne (sub_left_inj.mp t)

theorem dichotomy (b : (q,u)∈slice m E ℓ n) (r : slice m E ℓ n ⊆ S)
    (k : S ⊆ m.shell E ℓ) :
    (instant q u ∧ {v : Triple | (q,v)∈S}={u}) ∨ (¬instant q u ∧ Oval.Full S q) := by
  by_cases h : instant q u
  · exact Or.inl ⟨h,singleton h k (r b)⟩
  have y : ¬∀ w,legal q n w → power u w=0 := fun a=>h (rigid b.1.1.1 b.2 a)
  push Not at y
  obtain ⟨_,l,a⟩:=y
  obtain ⟨g,i,j⟩:=many b l a
  exact Or.inr ⟨h,g,i,fun t=>r (j t)⟩

theorem finite_iff (b : (q,u)∈slice m E ℓ n) (r : slice m E ℓ n ⊆ S)
    (k : S ⊆ m.shell E ℓ) :
    Set.Finite {v : Triple | (q,v)∈S} ↔ instant q u := by
  rcases dichotomy b r k with ⟨h,e⟩|⟨h,e⟩
  · rw [e];exact iff_of_true (Set.finite_singleton _) h
  exact iff_of_false e.infinite h

end
end Three.RateRigid
