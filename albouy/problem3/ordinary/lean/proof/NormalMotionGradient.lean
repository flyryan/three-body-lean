import NormalMotionRate

/-! At every member the plane gradient and the rate of turn have zero cross product. -/
namespace Three.NormalMotion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial Directions RealPhase.Data.Frame
variable {f : Normals} {t : ℝ} {x y z l : V ℝ}


lemma physical (v : m.Valid r) (k : observe (relative r) ∘ m.L=ℓ) :
    area r ×₃ (observe (relative r) ∘ (m.derivative ∘ normalXY))=
      turn (α m) (β m) (γ m) ℓ (r.1.b-r.1.a) (r.1.c-r.1.b) := by
  rw [←read_area v,←(Tilt.read_pair v).1,←(Tilt.read_pair v).2,
    normalXY,dif_cross m.law,Xcol,Ycol,m.dpos,m.dpos,map_cross,map_addv,map_cross,map_cross,
    m.ve_one,m.ve_two,map_subv,map_subv,smap,smap,smap,smap,c11,c12,c22,
    read_scalar v,read_scalar v,read_scalar v]
  apply kinematic
  rw [L,map_addv,map_cross,map_cross] at k
  exact k.symm

lemma exact_turn (s : S ⊆ m.shell h ℓ) (u : m.Persists S) (v : f∈Directions.cone S)
    (w : t≠0) (j : r∈S) :
    (eval (t • area r) ∘ grad f) ×₃
      turn (α m) (β m) (γ m) ℓ (r.1.b-r.1.a) (r.1.c-r.1.b)=0 := by
  have g : ∀ r∈S, m.Valid r := fun _ i => (s i).1
  let φ := observe (relative r)
  have a := (read_angular (g r j)).trans (s j).2.2
  have b := Directions.slope_zero w (fun _ z => Directions.at_point (g r j) j v z)
  have c : (φ ∘ (m.derivative ∘ normalXY)) ⋆₃ (φ ∘ (Directions.scaled t ∘ grad f))=0 :=
    Directions.orthogonal (φ:=φ) w v (D:=φ ∘ m.derivative) (m.law.post φ)
      (fun r => by rw [Function.comp_apply,m.dsc,map_zero])
      (fun p h => invariant_set g u p h _ (Set.mem_image_of_mem _ j))
  change _ ⋆₃ ((φ.comp (Directions.scaled t)) ∘ grad f)=0 at c
  rw [show φ.comp (Directions.scaled t)=eval (t • area r) from Directions.reading (g r j) _] at c
  rw [←physical (g r j) a,double_cross,dot_comm _ (area r),b,dot_comm,c,
    zero_smul,zero_smul,sub_zero]

end
end Three.NormalMotion
