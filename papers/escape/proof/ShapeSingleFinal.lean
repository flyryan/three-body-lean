import ShapeSingleArc

/-! Unrestricted choice of the distinguished edge. -/
namespace Three.ShapeSingle
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler Symmetry ShapeTime 
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot} {b f : ℝ}


open ShapeChoice

lemma transport (q : relation t b f r) (g : similar r z) : relation t b f z := by
  obtain ⟨a,_,d⟩:=g
  unfold relation at q ⊢
  rw [d,d,d]
  linear_combination a^2*q

theorem ordinary (c : m.CartesianMotion I p v) (u : s∈I)
    (b₀ : 0<b) (f₀ : 0<f) :
    (∀ t'∈I,relation t b f (p t',v t')) ↔
      relation t b f (p s,v s) ∧ fixed m (p s,v s) :=
  ⟨fun e=>⟨e s u,ShapeChoice.detect c u (ShapeSingle.motion c u b₀ f₀ e)⟩,
   fun ⟨q,d⟩ _ j=>ShapeSingle.transport q ((ShapeChoice.classify c u).mpr d _ j)⟩

theorem launch (w : m.Valid r) (b₀ : 0<b) (f₀ : 0<f) :
    (∃ I p v,m.CartesianMotion I p v ∧ (0:ℝ)∈I ∧ (p 0,v 0)=r ∧
      ∀ t'∈I,relation t b f (p t',v t')) ↔ relation t b f r ∧ fixed m r := by
  constructor
  · rintro ⟨I,p,v,c,u,rfl,g⟩
    exact (ordinary c u b₀ f₀).mp g
  obtain ⟨J,q,y,j,x₁,x₂,c⟩:=m.local_existence w
  have k:(q 0,y 0)=r:=Prod.ext x₁ x₂
  intro h₀
  exact ⟨J,q,y,c,j,k,(ordinary c j b₀ f₀).mpr (k.symm ▸ h₀)⟩

theorem preserved (w : ∀ r∈S,m.Valid r) (d : m.Persists S)
    (b₀ : 0<b) (f₀ : 0<f) (g : ∀ r∈S,relation t b f r) :
    ∀ r∈S,fixed m r := by
  intro z i
  obtain ⟨J,q,y,j,x₁,x₂,c⟩:=m.local_existence (w _ i)
  have k : (q 0,y 0)=z:=Prod.ext x₁ x₂
  rw [←k] at i ⊢
  exact ((ordinary (t:=t) c j b₀ f₀).mp (fun _ h=>g _ (d c j h i))).2

end
end Three.ShapeSingle
