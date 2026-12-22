import ShapeRankPair

/-! All homogeneous linear laws, with coefficients allowed to vanish. -/
namespace Three.ShapeRank
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler Symmetry ShapeTime ShapeChoice
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot} {b f : ℝ} {w : Edge → ℝ}


theorem ordinary (c : m.CartesianMotion I p v) (u : s∈I) (d : w≠0) :
    (∀ x∈I,law w (p x,v x)) ↔
      (law w (p s,v s) ∧ fixed m (p s,v s)) ∨
        ∃ t,difference w t ∧ IsoCartesian.test m t (p s,v s) := by
  constructor
  · intro g
    by_cases k : ∀ i,w i≠0
    · exact .inl ⟨g _ u,triple c u k g⟩
    push Not at k
    obtain ⟨t,h₀⟩:=k
    exact (double c u d h₀ g).imp (fun q=>⟨g _ u,q⟩) (fun q=>⟨t,q⟩)
  rintro (⟨q,y⟩|⟨t,f,y⟩) x j
  · exact spread q ((ShapeChoice.classify c u).mpr y x j)
  exact same f ((IsoCartesian.fixed_iff c u).mpr y _ (holds j))

theorem launch (z : m.Valid r) (d : w≠0) :
    (∃ I p v,m.CartesianMotion I p v ∧ (0:ℝ)∈I ∧ (p 0,v 0)=r ∧
      ∀ t'∈I,law w (p t',v t')) ↔ (law w r ∧ fixed m r) ∨
        ∃ t,difference w t ∧ IsoCartesian.test m t r := by
  constructor
  · rintro ⟨I,p,v,c,u,rfl,g⟩
    exact (ordinary c u d).mp g
  obtain ⟨J,q,y,j,x₁,x₂,c⟩:=m.local_existence z
  have k:(q 0,y 0)=r:=Prod.ext x₁ x₂
  intro h₀
  exact ⟨J,q,y,c,j,k,(ordinary c j d).mpr (k.symm ▸ h₀)⟩

theorem preserved (z : ∀ r∈S,m.Valid r) (p₀ : m.Persists S) (d : w≠0)
    (g : ∀ r∈S,law w r) :
    ∀ r∈S,fixed m r ∨ ∃ t,difference w t ∧ IsoCartesian.test m t r := by
  intro x j
  obtain ⟨J,q,y,i,x₁,x₂,c⟩:=m.local_existence (z _ j)
  have k : (q 0,y 0)=x:=Prod.ext x₁ x₂
  rw [←k] at j ⊢
  exact ((ordinary c i d).mp (fun _ h=>g _ (p₀ c i h j))).imp_left And.right

end
end Three.ShapeRank
