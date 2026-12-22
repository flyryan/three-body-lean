import ShapeChoiceClasses

/-! A single state decides a homogeneous linear constraint with positive weights other than the right angle. -/
namespace Three.ShapeChoice
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler Symmetry ShapeTime
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot} {b f : ℝ}


lemma transport (q : weighted t b f r) (g : similar r z) : weighted t b f z := by
  obtain ⟨a,_,d⟩:=g
  unfold ShapeTime.weighted at q ⊢
  rw [d,d,d]
  linear_combination a^2*q

theorem ordinary (c : m.CartesianMotion I p v) (u : s∈I)
    (b₀ : 0<b) (f₀ : 0<f) (n : f≠1 ∨ b≠1) :
    (∀ t'∈I,weighted t b f (p t',v t')) ↔
      weighted t b f (p s,v s) ∧ fixed m (p s,v s) :=
  ⟨fun e=>⟨e s u,detect c u (ShapeTime.motion c u b₀ f₀ n e)⟩,
   fun ⟨q,d⟩ _ j=>transport q ((classify c u).mpr d _ j)⟩

theorem launch (w : m.Valid r) (b₀ : 0<b) (f₀ : 0<f) (n : f≠1 ∨ b≠1) :
    (∃ I p v,m.CartesianMotion I p v ∧ (0:ℝ)∈I ∧ (p 0,v 0)=r ∧
      ∀ t'∈I,weighted t b f (p t',v t')) ↔ weighted t b f r ∧ fixed m r := by
  constructor
  · rintro ⟨I,p,v,c,u,rfl,g⟩
    exact (ordinary c u b₀ f₀ n).mp g
  obtain ⟨J,q,y,j,x₁,x₂,c⟩:=m.local_existence w
  have k:(q 0,y 0)=r:=Prod.ext x₁ x₂
  intro h₀
  exact ⟨J,q,y,c,j,k,(ordinary c j b₀ f₀ n).mpr (k.symm ▸ h₀)⟩

theorem preserved (w : ∀ r∈S,m.Valid r) (d : m.Persists S)
    (b₀ : 0<b) (f₀ : 0<f) (n : f≠1 ∨ b≠1) (g : ∀ r∈S,weighted t b f r) :
    ∀ r∈S,fixed m r := by
  intro z i
  obtain ⟨J,q,y,j,x₁,x₂,c⟩:=m.local_existence (w _ i)
  have k : (q 0,y 0)=z:=Prod.ext x₁ x₂
  rw [←k] at i ⊢
  exact ((ordinary (t:=t) c j b₀ f₀ n).mp (fun _ h=>g _ (d c j h i))).2

end
end Three.ShapeChoice
