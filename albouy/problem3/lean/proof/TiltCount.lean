import TiltProjection

/-! Count the independent relations on the six positions at a
noncollinear prime by dropping the three angular equations. -/
namespace Three.RealPhase.Data.Tilt
noncomputable section
open Restriction Symmetry MvPolynomial
variable {P : Ideal Phase} {m : Data} {h : ℝ} {ℓ : V ℝ} {len : ℕ∞}

lemma angular (p : P.IsPrime) (t : P.height≤len+1+1+1)
    (k : ∀ i, m.errL ℓ i∈P) (noncol : ∃ i, normalXY i∉P) :
    (projection P).height≤len := by
  obtain ⟨i,n⟩ := noncol
  have a := dot_mem_col k Xcol
  have b := dot_mem_col k Ycol
  have d := m.impulse_law 0 (unit i)
  have e := m.impulse_law (unit i) 0
  have f := m.impulse_law Ycol 0
  have u : m.impulse 0 (unit i) (m.errL ℓ ⋆₃ Ycol)=0 := by rw [m.dot_y_imp,cross_zero,zero_dot]
  have v : m.impulse 0 (unit i) (m.errL ℓ i)=0 := by
    rw [m.basis_imp,cross_zero,zero_add,cross_self_comp]
  have w : m.impulse (unit i) 0 (m.errL ℓ i)=0 := by
    rw [m.basis_imp,cross_zero,add_zero,cross_self_comp]
  have j : m.impulse Ycol 0 (m.errL ℓ i)=normalXY i := by
    rw [m.basis_imp,cross_zero,add_zero];rfl
  have s := (by rw [m.x_first];exact n :
    m.impulse 0 (unit i) (m.errL ℓ ⋆₃ Xcol)∉P)
  have z := (by rw [m.y_first];simpa using n :
    m.impulse (unit i) 0 (m.errL ℓ ⋆₃ Ycol)∉P)
  obtain ⟨U,hU,uP,tU,r⟩ := drop_one (n:=len+1+1) d p t a s
  obtain ⟨V,hV,vU,tV,l⟩ := drop_one (n:=len+1) e hU tU (r _ b u) (fun y => z (uP.le y))
  have q := l _ (r _ (k i) v) w
  obtain ⟨W,hW,wV,tW,o⟩ := drop_one (n:=len) f hV tV q
    (fun y => n (uP.le (vU.le (by rw [←j];exact y))))
  apply le_trans _ ((height hW).trans tW)
  apply Ideal.height_mono
  intro F e
  change C (pos F)∈P at e
  exact o _ (l _ (r _ e (derivVec_C _ _)) (derivVec_C _ _)) (derivVec_C _ _)

lemma joint (p : P.IsPrime) (t : P.height≤len+1+1+1+1) (j : m.joint h ℓ≤P)
    (noncol : ∃ i, normalXY i∉P) : (projection P).height≤len := by
  obtain ⟨Q,q,k,b,e⟩ := m.after_h p j
  obtain ⟨i,n⟩ := noncol
  apply le_trans _ (angular q (rank_step p q k t) b ⟨i,fun a => n (k.le a)⟩)
  exact Ideal.height_mono (fun F g => e (pos F) g)

lemma tri {S : Set Snapshot} (s : S ⊆ m.shell h ℓ) (t : (equationsOf S).height≤6)
    (p : (equationsOf S).IsPrime) (d : m.Invariant (equationsOf S)) :
    ∃ i, normalXY i∉equationsOf S := by
  obtain ⟨r,j,v⟩ := noncollinear_six s p d t
  obtain ⟨i,z⟩ := exists_coord v
  exact ⟨i,fun b => z ((congrFun (read_area (s j).1) i).symm.trans
    (b _ (Set.mem_image_of_mem _ j)))⟩

end
end Three.RealPhase.Data.Tilt
