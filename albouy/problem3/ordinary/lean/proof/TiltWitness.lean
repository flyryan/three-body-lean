import TiltKinematic

/-! The three available tangent directions of the normal must be
dependent, even if the direction equation has a singular real locus. -/
namespace Three.RealPhase.Data.Tilt
noncomputable section
open Directions Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

def obstruction (m : Data) (ℓ : V ℝ) :=
  (normalXY ×₃ ((sc ∘ ℓ) ×₃ normalXY)) ⋆₃ (m.derivative ∘ normalXY)

theorem obstructed (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (t : (cartEquations S).height=6) (u : m.Persists S)
    (l : ℓ≠0) (b : planeRelation S) : obstruction m ℓ∈equationsOf S := by
  have g : ∀ r∈S, m.Valid r := fun _ k => (s k).1
  have q := (same_prime s).mp p
  obtain ⟨D,a⟩ := m.spin ℓ
  have k := a.rigid_plane s (cross_self _) u p t (Or.inl l)
  obtain ⟨f,v,y,w,i,e⟩ := available g (has_snapshot q) b
  apply (q.mem_or_mem (show Directions.scaled y (grad f i)*obstruction m ℓ∈equationsOf S from ?_)).resolve_left e
  rintro _ ⟨r,j,rfl⟩
  let φ := observe (relative r)
  let M := φ ∘ (Directions.scaled y ∘ grad f)
  rw [map_mul]
  by_cases n : φ (obstruction m ℓ)=0
  · exact (congrArg (_ * ·) n).trans (mul_zero _)
  have A : (φ ∘ normalXY) ⋆₃ M=0 := by
    dsimp only [M]
    rw [←map_dot]
    exact Directions.radial g v w _ (Set.mem_image_of_mem _ j)
  have B : (φ ∘ ((sc ∘ ℓ) ×₃ normalXY)) ⋆₃ M=0 := by
    have z := Directions.orthogonal (φ:=φ) w v (D:=φ ∘ D) (a.change.law.post φ)
      (fun r => by rw [Function.comp_apply,a.const,map_zero])
      (fun p h => k p h _ (Set.mem_image_of_mem _ j))
    rw [Function.comp_assoc,spin_normal a] at z
    exact z
  have C : (φ ∘ (m.derivative ∘ normalXY)) ⋆₃ M=0 :=
    Directions.orthogonal (φ:=φ) w v (D:=φ ∘ m.derivative) (m.law.post φ)
      (fun r => by rw [Function.comp_apply,m.dsc,map_zero])
      (fun p h => invariant_set g u p h _ (Set.mem_image_of_mem _ j))
  rw [obstruction,map_dot,map_cross] at n
  exact (congrArg (· * _) (congrFun (perp_zero n A B C) i)).trans (zero_mul _)

lemma geometric (m : Data) (ℓ : V ℝ) {r : Snapshot} (v : m.Valid r)
    (k : observe (relative r) ∘ m.L=ℓ) :
    let φ := observe (relative r)
    φ (obstruction m ℓ)= -K (α m) (β m) (γ m) ℓ (φ ∘ Xcol) (φ ∘ Ycol) := by
  dsimp only
  rw [obstruction,map_dot,map_cross,map_cross,
    show observe (relative r) ∘ (sc ∘ ℓ)=ℓ from funext fun _ => read_scalar v _,
    normalXY,dif_cross m.law,Xcol,Ycol,m.dpos,m.dpos,map_cross,map_addv,map_cross,map_cross,
    m.ve_one,m.ve_two,map_subv,map_subv,smap,smap,smap,smap,c11,c12,c22,
    read_scalar v,read_scalar v,read_scalar v]
  apply kinematic
  rw [L,map_addv,map_cross,map_cross] at k
  exact k.symm

end
end Three.RealPhase.Data.Tilt
