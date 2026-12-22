import ShapeRankSigns

/-! Two surviving terms fix a length ratio even at a collinear launch. -/
namespace Three.ShapeRank
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler Symmetry ShapeTime ShapeChoice
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot} {b f : ℝ} {w : Edge → ℝ}


lemma right_ne (z : m.Valid r) (d : w≠0) (h₀ : w t=0) (g : law w r) :
    w (Axial.right t)≠0 := by
  intro h₁
  have y:=read t g
  rw [h₀,h₁,zero_mul,zero_mul,add_zero,add_zero] at y
  have h₂:=(mul_eq_zero.mp y).resolve_right (pow_pos (length_pos z _) 2).ne'
  apply d
  funext i
  rcases index t i with rfl|rfl|rfl
  · exact h₀
  · exact h₂
  exact h₁

lemma common {z₁ : Snapshot} (z : m.Valid r) (d : w≠0) (h₀ : w t=0) (g : law w r)
    (z' : m.Valid z₁) (g' : law w z₁) :
    RatioTrace.shape t (RealPhase.dist r.1.pair (Axial.right t) /
      RealPhase.dist r.1.pair (Axial.left t)) z₁ := by
  have c:=right_ne z d h₀ g
  have i:=length_pos z (Axial.left t)
  have j:=length_pos z (Axial.right t)
  have k:=length_pos z' (Axial.left t)
  have ℓ:=length_pos z' (Axial.right t)
  unfold RatioTrace.shape
  apply (sq_eq_sq₀ ℓ.le (mul_pos (div_pos j i) k).le).mp
  field_simp
  apply mul_left_cancel₀ c
  have h:=read t g
  have q:=read t g'
  rw [h₀,zero_mul,add_zero] at h q
  linear_combination RealPhase.dist r.1.pair (Axial.left t)^2*q -
    RealPhase.dist z₁.1.pair (Axial.left t)^2*h

lemma twin (z : m.Valid r) (h₀ : w t=0) (q : IsoCartesian.equalAt t r)
    (g : law w r) : difference w t := by
  have h:=read t g
  unfold IsoCartesian.equalAt at q
  rw [h₀,zero_mul,add_zero,←q,←add_mul] at h
  exact ⟨h₀,(mul_eq_zero.mp h).resolve_right (pow_pos (length_pos z (Axial.left t)) 2).ne'⟩

lemma either (c : m.CartesianMotion I p v) (u : s∈I)
    (h₀ : w t=0) (g : ∀ x∈I,law w (p x,v x)) (y : ℝ) (a : 0<y)
    (q : ∀ x∈I,RatioTrace.shape t y (p x,v x)) :
    fixed m (p s,v s) ∨ difference w t ∧ IsoCartesian.test m t (p s,v s) := by
  by_cases e : y=1
  · have pair : IsoCartesian.pairs t (arc I p v) := by
      rintro _ ⟨x,j,rfl⟩
      have b:=q x j
      unfold RatioTrace.shape at b
      rw [e,one_mul] at b
      exact b.symm
    exact .inr ⟨twin (Trace.valid c _ (holds u)) h₀ (pair _ (holds u)) (g s u),
      (IsoCartesian.fixed_iff c u).mp pair⟩
  left
  exact Or.inl ((SpaceRatio.ordinary (t:=t) c u a e).mp q).2


lemma double (c : m.CartesianMotion I p v) (u : s∈I) (d : w≠0)
    (h₀ : w t=0) (g : ∀ x∈I,law w (p x,v x)) :
    fixed m (p s,v s) ∨ difference w t ∧ IsoCartesian.test m t (p s,v s) := by
  have z : m.Valid (p s,v s):=Trace.valid c _ (holds u)
  refine either c u h₀ g _ (div_pos (length_pos z (Axial.right t))
    (length_pos z (Axial.left t))) ?_
  intro x j
  exact common (r:=(p s,v s)) (z₁:=(p x,v x)) z d h₀ (g s u)
    (Trace.valid c _ (holds j)) (g x j)

end
end Three.ShapeRank
