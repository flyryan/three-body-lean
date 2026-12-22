import RatioTraceData

/-! Transfer the two vanishing determinants to a differential field and straightness back. -/
namespace Three.RatioTrace
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


lemma lift (b : ∀ r∈S,m.Valid r) (k : RingHom.ker φ=equationsOf S)
    (v : ∀ r∈S,flat r) (t : Edge) :
    let N := (φ ∘ arm t position) ×₃ (φ ∘ RatioVertex.other t position)
    N ⋆₃ (φ ∘ arm t velocity)=0 ∧ N ⋆₃ (φ ∘ RatioVertex.other t velocity)=0 := by
  dsimp only
  rw [←map_cross,←map_dot,←map_dot,←RingHom.mem_ker,←RingHom.mem_ker,k]
  constructor
  · rintro _ ⟨r,i,rfl⟩
    rw [map_dot,map_cross,arm_scale,other_scale,arm_scale,read_q (b r i),read_v (b r i)]
    exact (test t (v r i)).1
  rintro _ ⟨r,i,rfl⟩
  rw [map_dot,map_cross,arm_scale,other_scale,other_scale,read_q (b r i),read_v (b r i)]
  exact (test t (v r i)).2

lemma down (b : ∀ r∈S,m.Valid r) (k : RingHom.ker φ=equationsOf S)
    (p : (φ ∘ arm t position) ×₃ (φ ∘ RatioVertex.other t position)=0) :
    Ruler.Straight S := by
  rw [←map_cross] at p
  intro r i
  have q : observe (relative r) ∘ (arm t position ×₃ RatioVertex.other t position)=0 := by
    funext n
    have u : φ ((arm t position ×₃ RatioVertex.other t position) n)=0:=congrFun p n
    rw [←RingHom.mem_ker,k] at u
    exact u _ (Set.mem_image_of_mem relative i)
  rw [map_cross,arm_scale,other_scale,read_q (b r i),RatioVertex.normal] at q
  split at q
  · exact q
  exact neg_eq_zero.mp q

end
end Three.RatioTrace
