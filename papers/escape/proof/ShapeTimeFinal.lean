import ShapeTimeData

/-! A single scale multiplies all three distances on the whole ordinary arc. -/
namespace Three.ShapeTime
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler Symmetry
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot} {b f : ℝ} {i j : Edge}


def similar (r z : Snapshot) := ∃ a : ℝ, 0<a ∧
  ∀ i : Edge,RealPhase.dist z.1.pair i=a*RealPhase.dist r.1.pair i

lemma length_pos (w : m.Valid r) (i) : 0<RealPhase.dist r.1.pair i :=
  lt_of_le_of_ne (Real.sqrt_nonneg _) (r.1.admissible.mpr w.1 i).symm

theorem motion (c : m.CartesianMotion I p v) (u : s∈I) (b₀ : 0<b) (f₀ : 0<f)
    (n : f≠1 ∨ b≠1) (g : ∀ t'∈I,weighted t b f (p t',v t')) :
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
  have g' : ∀ r∈arc I p v,weighted t b f r:=by rintro _ ⟨t',i,rfl⟩; exact g t' i
  obtain ⟨h₁,h₂⟩:=ShapeOrder.weighted_orders (realize d₀ y t)
    (RatioVertex.positive _ _ _) (RatioVertex.positive _ _ _) (RatioVertex.positive _ _ _)
    (lengths _) (lengths _) (lengths _) (φ.comp sc) (RatioVertex.fixed y) b₀ f₀ n
    (lift_weighted (Trace.valid c) k g')
  intro x hx
  have a:=length_pos (Trace.valid c _ (holds u)) (Axial.left t)
  have a' :=length_pos (Trace.valid c _ (holds hx)) (Axial.left t)
  refine ⟨_,div_pos a' a,fun i=>?_⟩
  have hup : i=Axial.left t ∨ i=Axial.right t ∨ i=t := by cases i <;> cases t <;> decide
  rcases hup with rfl|rfl|rfl
  · exact (div_mul_cancel₀ _ a.ne').symm
  · rw [constant_ratio c u k y h₁ x hx]
    ring
  rw [constant_ratio c u k y h₂ x hx]
  ring

end
end Three.ShapeTime
