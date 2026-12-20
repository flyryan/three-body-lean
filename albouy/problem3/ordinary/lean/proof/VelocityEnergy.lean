import VelocitySlice

/-! The restricted energy is prime and does not divide the angular
magnitude equation when the latter has a nonzero prescribed value. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
variable {E : Type} [Field E] {m : Data} {P : Ideal Phase} {φ : Phase →+* E}
    {b : Idx → domain} {r : Vel E}

lemma slice_sc (φ : Phase →+* E) (b : Idx → domain) (r : Vel E) (a : ℝ) :
    slice φ b r (sc a)=C ((φ.comp sc) a) := slice_C _ _ _ _

lemma slice_vel (φ : Phase →+* E) (b : Idx → domain) (r : Vel E) :
    WeightV 1 (slice φ b r ∘ edgeV .x) ∧ WeightV 1 (slice φ b r ∘ edgeV .y) :=
  ⟨fun i => by change Hom 1 (slice φ b r (X (.inl i)));rw [slice_X];exact retract_weight ..,
   fun i => by change Hom 1 (slice φ b r (X (.inr i)));rw [slice_X];exact retract_weight ..⟩

lemma slice_mass (m : Data) (φ : Phase →+* E) (b : Idx → domain) (r : Vel E) :
    WeightV 1 (slice φ b r ∘ m.P₁) ∧ WeightV 1 (slice φ b r ∘ m.P₂) := by
  obtain ⟨x,y⟩ := slice_vel φ b r
  simp only [P₁,P₂,smap,map_addv,slice_C]
  exact ⟨((x.scale _).add (y.scale _)).scale _,((x.scale _).add (y.scale _)).scale _⟩

lemma slice_L (m : Data) (φ : Phase →+* E) (b : Idx → domain) (r : Vel E) :
    WeightV 1 (slice φ b r ∘ m.L) := by
  obtain ⟨x,y⟩ := m.slice_mass φ b r
  have q (e) : WeightV 0 (slice φ b r ∘ edgeP e) := by
    intro i
    change Hom 0 (slice φ b r (C (edgeQ e i)))
    rw [slice_C]
    exact isHomogeneous_C _ _
  rw [L,map_addv,map_cross,map_cross]
  exact ((q .x).wedge x).add ((q .y).wedge y)

lemma slice_bound (m : Data) (φ : Phase →+* E) (b : Idx → domain) (r : Vel E) (h : ℝ) :
    (slice φ b r (m.H-sc h)).totalDegree≤2 := by
  obtain ⟨x,y⟩ := slice_vel φ b r
  obtain ⟨u,v⟩ := m.slice_mass φ b r
  rw [map_sub,H,map_sub,slice_sc,U,slice_C,T,map_mul,slice_C,map_add,map_dot,map_dot]
  exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans
    (max_le (((x.dot u).add (y.dot v)).C_mul _).totalDegree_le (by rw [totalDegree_C];exact Nat.zero_le _))) (by simp))

lemma slice_formula (m : Data) (φ : Phase →+* E) (r : Vel E) (h : ℝ)
    (x : Vel E) (e : cov φ b x=0) :
    eval x (slice φ b r (m.H-sc h))=
      (m.kineticSix (φ.comp sc)).B x x-(φ m.U+φ (sc h)) := by
  let f := (eval x).comp (slice φ b r)
  have a : f ∘ edgeV .x=xx x := funext fun i => slice_at r e (.inl i)
  have d : f ∘ edgeV .y=yy x := funext fun i => slice_at r e (.inr i)
  have k (u : domain) : f (C u)=φ (C u) := by
    unfold f
    rw [RingHom.comp_apply,slice_C,eval_C]
  change f (m.H-C (line h))=_
  rw [map_sub,k,H,map_sub,T,map_mul,k,map_add,map_dot,map_dot,a,d]
  simp only [P₁,P₂,smap,map_addv,k,a,d,U]
  rw [sub_sub]
  rfl

lemma slice_wide [CharZero E] (m : Data) (t : cov φ b r=1) (h : ℝ) :
    Wide (slice φ b r (m.H-sc h)) :=
  (m.kineticSix (φ.comp sc)).wide _ _ t _ _ (m.slice_formula φ r h)

lemma slice_no_square [CharZero E] (m : Data) (t : cov φ b r=1) (h : ℝ)
    {s : ℝ} (n : s≠0) : ¬slice φ b r (m.H-sc h) ∣ slice φ b r (m.S-sc s) := by
  rw [map_sub (slice φ b r) m.S,S,map_dot,slice_sc]
  have z (i) : eval (0:Vel E) ((slice φ b r ∘ m.L) i)=0 := by
    rw [MvPolynomial.eval_zero]
    change ((slice φ b r ∘ m.L) i).coeff 0=0
    by_contra e
    have d := m.slice_L φ b r i e
    simp at d
  apply (m.slice_wide t h).not_dvd _ (fun i => (m.slice_L φ b r i).totalDegree_le)
  intro v
  have a := congrArg (eval (0:Vel E)) v
  rw [map_sub,map_dot,eval_C,map_zero,
    show eval (0:Vel E) ∘ (slice φ b r ∘ m.L)=0 from funext z,zero_dot,
    zero_sub,neg_eq_zero] at a
  exact (map_ne_zero_iff _ (φ.comp sc).injective).mpr n a
end
end Three.RealPhase.Data
