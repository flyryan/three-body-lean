import ShapeTimeFinal

/-! The only two shape-preserving possibilities on a real ordinary arc. -/
namespace Three.ShapeChoice
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler Symmetry ShapeTime
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot} {b f : ℝ}


def fixed (m : Data) (r : Snapshot) := LineLaunch.test m r ∨ IsoEqual.test r

lemma side (c : m.CartesianMotion I p v) (u : s∈I)
    (g : ∀ t'∈I,similar (p s,v s) (p t',v t')) (n : ¬LineLaunch.test m (p s,v s))
    (t : Edge) :
    RealPhase.dist (p s).pair (Axial.right t)=RealPhase.dist (p s).pair (Axial.left t) := by
  have i:=length_pos (Trace.valid c _ (holds u)) (Axial.right t)
  have j:=length_pos (Trace.valid c _ (holds u)) (Axial.left t)
  by_contra h
  apply n
  refine ((SpaceRatio.ordinary (t:=t) c u (div_pos i j)
    (fun e=>h ((div_eq_one_iff_eq j.ne').mp e))).mp ?_).2
  intro x hx
  obtain ⟨a,_,z⟩:=g x hx
  change ∀ e,RealPhase.dist (p x).pair e=a*RealPhase.dist (p s).pair e at z
  change RealPhase.dist (p x).pair _=_*RealPhase.dist (p x).pair _
  rw [z,z,mul_left_comm,div_mul_cancel₀ _ j.ne']

lemma detect (c : m.CartesianMotion I p v) (u : s∈I)
    (g : ∀ t'∈I,similar (p s,v s) (p t',v t')) : fixed m (p s,v s) := by
  by_cases h : LineLaunch.test m (p s,v s)
  · exact Or.inl h
  apply Or.inr
  apply (IsoEqual.arc_iff c u).mp
  have e (i : Edge) : RealPhase.dist (p s).pair i=RealPhase.dist (p s).pair .x := by
    cases i
    · rfl
    · exact side c u g h .z
    exact side c u g h .y
  intro x hx i j
  obtain ⟨a,_,z⟩:=g x hx
  change ∀ e,RealPhase.dist (p x).pair e=a*RealPhase.dist (p s).pair e at z
  rw [z,z,e i,e j]

theorem classify (c : m.CartesianMotion I p v) (u : s∈I) :
    (∀ t'∈I,similar (p s,v s) (p t',v t')) ↔ fixed m (p s,v s) := by
  refine ⟨detect c u,?_⟩
  intro q t' i
  have a:=length_pos (Trace.valid c _ (holds u)) .x
  have z:=length_pos (Trace.valid c _ (holds i)) .x
  refine ⟨_,div_pos z a,fun e=>?_⟩
  change RealPhase.dist (p t').pair e=_*RealPhase.dist (p s).pair e
  rcases q with l|l
  · obtain ⟨_,k⟩:=(LineLaunch.on_motion c u).mp l
    rw [RatioLaunch.distance (k _ (holds i)) e,RatioLaunch.distance (k _ (holds u)) e,
      mul_left_comm,div_mul_cancel₀ _ a.ne']
  have h:=(IsoEqual.arc_iff c u).mpr l
  rw [h _ i e .x,h _ u e .x,div_mul_cancel₀ _ a.ne']

end
end Three.ShapeChoice
