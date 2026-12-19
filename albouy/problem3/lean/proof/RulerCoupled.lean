import RulerFlow

/-! On a turning line the velocity columns have exactly the same ratio as the position columns. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {D Z : E → E}


variable [LinearOrder E] [IsStrictOrderedRing E]
  {X Y U W J K : V E} {t : E}

lemma velocities (d : Law D) (l : X ×₃ Y=0) (g : Y=t • X)
    (a : D ∘ X=U) (b : D ∘ Y=W) (c : D ∘ U=J) (e : D ∘ W=K)
    (v : X ×₃ J=0) (z : X ×₃ K=0) :
    X ×₃ W=t • (X ×₃ U) ∧ U ×₃ W=0 := by
  have k := dif_cross d X Y
  rw [l,dif_zero d,a,b] at k
  have h := congrArg (D ∘ ·) k
  rw [dif_zero d,dif_add d,dif_cross d,dif_cross d,a,b,c,e,g,cross_scaled,
    cross_flip J X,v,neg_zero,smul_zero,z,zero_add,add_zero] at h
  rw [g,cross_scaled,cross_flip U X,smul_neg,eq_comm,neg_add_eq_zero] at k
  refine ⟨k.symm,?_⟩
  rw [←two_smul E] at h
  exact (smul_eq_zero.mp h.symm).resolve_left two_ne_zero

lemma turning (a : X ×₃ U≠0) (b : X ×₃ W=t • (X ×₃ U)) (h : U ×₃ W=0) :
    W=t • U := by
  have u : U≠0 := fun z => a (by rw [z,cross_zero])
  obtain ⟨s,e⟩ := Symmetry.Gram.Coordinates.proportional h (Umbilic.pos u).ne'
  rw [e,cross_scaled] at b
  exact e.trans (congrArg (· • U) (smul_left_injective E a b))

lemma At.coupled (w : At m h ℓ S φ) (s : Straight S)
    (p : m.Persists S) (g : y (φ ∘ position)=t • x (φ ∘ position)) :
    x (φ ∘ position) ×₃ y (φ ∘ velocity)=
        t • (x (φ ∘ position) ×₃ x (φ ∘ velocity)) ∧
      x (φ ∘ velocity) ×₃ y (φ ∘ velocity)=0 := by
  obtain ⟨F,f,c⟩ := w.flow p
  have a : F ∘ φ ∘ position=φ ∘ velocity := by
    funext i
    change F (φ (position i))=φ (velocity i)
    rw [c,position,m.Dq];rfl
  have b : F ∘ φ ∘ velocity=φ ∘ m.derivative ∘ velocity :=
    funext fun i => c _
  obtain ⟨l,z⟩ := w.accel s
  exact velocities f (w.straight s) g (congrArg x a) (congrArg y a)
    (congrArg x b) (congrArg y b) l z

end
end Three.Ruler
