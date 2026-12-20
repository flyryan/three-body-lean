import RadialKick

/-! Vary the energy while leaving the chosen edge velocity and
all three angular components fixed. The second derivative prevents
a false loss of rank when the first derivative vanishes. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial Symmetry Restriction MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {u v : ℝ} {e : Edge}

lemma positive_square (m : Data) (h) (ℓ) (v : ℝ) (a : 0<u) :
    along u v ⋆₃ along u v∉Full m h ℓ := by
  obtain ⟨r,i,n⟩ := Shape.triangle m h ℓ
  intro b
  have k := b _ (Set.mem_image_of_mem _ i)
  rw [map_dot] at k
  apply (norm_positive _).ne' k
  intro z
  have f : along u v ×₃ Ycol=sc u • normalXY := by
    rw [along,sum_cross,scaled_cross,scaled_cross,cross_self,smul_zero,add_zero];rfl
  have l := congrArg (fun t => observe (relative r) ∘ t) f
  rw [map_cross,smap,read_area i.1,read_scalar i.1,z,zero_cross] at l
  exact (smul_ne_zero a.ne' n) l.symm

lemma held (m : Data) (e) (a b) (w : m.impulse a b (rate e)=0)
    (g : MvPolynomial (Option Edge) ℝ) :
    m.impulse a b (eval₂Hom sc (single e) g)=0 := by
  apply Three.Radial.fixed (m.impulse_law _ _) (m.impulse_const _ _) _ g
  apply Still.more _ w
  intro j
  rw [side,dif_sq (m.impulse_law _ _),m.fixed_col,dot_zero,mul_zero]

lemma chosen (z : ∀ t, kick m u v t ∘ edgeV e=0) (t : V Phase) (g) :
    kick m u v t (eval₂Hom sc (single e) g)=0 := by
  apply held
  change kick m u v t (rate e)=0
  rw [rate,dif_dot (kick_law _ _ _ _),z,dot_zero,add_zero]
  exact (congrArg (· ⋆₃ edgeV e) (m.fixed_col _ _ _)).trans (zero_dot _)

lemma release (a : 0<u) (z : ∀ t, kick m u v t ∘ edgeV e=0)
    {g} (y : eval₂Hom sc (single e) g∈Full m h ℓ) :
    ∃ Q : Ideal Phase, Q.IsPrime ∧ Q≤Full m h ℓ ∧ Q.height≤3 ∧
      (∀ i, m.errL ℓ i∈Q) ∧ eval₂Hom sc (single e) g∈Q := by
  let D := kick m u v (along u v)
  let P := Full m h ℓ
  have d : Law D := kick_law _ _ _ _
  have p : P.IsPrime := full_prime m h ℓ
  obtain ⟨r,t⟩ := joint_le.mp (level_below (Set.Subset.refl (m.shell h ℓ)))
  have k : core d P<P := by
    refine lt_of_le_not_ge (core_le d P) (fun b => ?_)
    have l : D (D (m.H-sc h))∈P := b r 2
    rw [show D (D (m.H-sc h))=_ from twice m u v h] at l
    exact p.mul_notMem (scalar_out p (positive m u v a).ne') (positive_square m h ℓ v a) l
  have q := core_prime sc d p
  refine ⟨_,q,k.le,rank_step p q k (n:=3) (by rw [show P.height=4 from full_height _ _ _];norm_num),?_,
    core_fixed d (chosen z _ _) y⟩
  intro i
  have w : D ∘ m.errL ℓ=0 := (angle m u v _ ℓ).trans (cross_self _)
  exact core_fixed d (congrFun w i) (t i)

#print axioms release
end
end Three.RealPhase.Data.Radial
