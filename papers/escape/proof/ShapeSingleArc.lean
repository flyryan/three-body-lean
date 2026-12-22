import ShapeSingleRates

/-! All three labeled choices of the single side. -/
namespace Three.ShapeSingle
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler Symmetry ShapeTime 
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot} {b f : ℝ}


theorem motion (c : m.CartesianMotion I p v) (u : s∈I) (b₀ : 0<b) (f₀ : 0<f)
    (g : ∀ t'∈I,relation t b f (p t',v t')) :
    ∀ t'∈I,similar (p s,v s) (p t',v t') := by
  have q : (equationsOf (arc I p v)).IsPrime:=by rw [exact_ideal c u];exact Trace.prime _ _
  obtain ⟨U,k,e₀⟩:=Jacobi.generic (W:=relative '' arc I p v) q
  let φ:=germAt U
  change RingHom.ker φ=equationsOf (arc I p v) at k
  have w (x) : φ x=0 ↔ x∈equationsOf (arc I p v) := by rw [←RingHom.mem_ker,k]
  have d : Rule φ (φ ∘ m.derivative):=m.law.post φ
  obtain ⟨F,d₀,l⟩:=(descend d (fun x y=>(w _).mpr (stable c x ((w _).mp y)))).total
  have y : ∀ x,F (φ x)=φ (m.derivative x):=fun x=>l _ _ ⟨x,rfl,rfl⟩
  have lengths (j:Edge):0<φ (rootVar j):=e₀ _ (Jacobi.pos_root (Trace.valid c) j)
  have g' : ∀ r∈arc I p v,relation t b f r:=by rintro _ ⟨t',i,rfl⟩; exact g t' i
  obtain ⟨h₁,h₂⟩:=rates d₀ y lengths b₀ f₀ (ShapeSingle.lift (Trace.valid c) k g')
  intro x hx
  have a:=length_pos (Trace.valid c _ (holds u)) t
  have a' :=length_pos (Trace.valid c _ (holds hx)) t
  refine ⟨_,div_pos a' a,fun i=>?_⟩
  have hup : i=t ∨ i=Axial.left t ∨ i=Axial.right t := by cases i <;> cases t <;> decide
  rcases hup with rfl|rfl|rfl
  · exact (div_mul_cancel₀ _ a.ne').symm
  · rw [constant_ratio c u k y h₁ x hx]
    ring
  rw [constant_ratio c u k y h₂ x hx]
  ring

end
end Three.ShapeSingle
