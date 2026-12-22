import RatioPlaneFinal

/-! On a straight prime family the sign of the directed ratio is fixed. -/
namespace Three.RatioEuler
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler 
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ}


lemma up (b : ∀ r∈S,m.Valid r) (k : RingHom.ker φ=equationsOf S)
    (g : Ruler.Straight S) (t : Edge) :
    (φ ∘ arm t position) ×₃ (φ ∘ RatioVertex.other t position)=0 := by
  rw [←map_cross]
  funext i
  change φ ((arm t position ×₃ RatioVertex.other t position) i)=0
  rw [←RingHom.mem_ker,k]
  rintro _ ⟨r,u,rfl⟩
  have z : observe (relative r) ∘ (arm t position ×₃ RatioVertex.other t position)=0 := by
    rw [map_cross,arm_scale,other_scale,read_q (b _ u),RatioVertex.normal]
    have h : B .x r.1.pair ×₃ B .y r.1.pair=0:=g r u
    rw [h,neg_zero,ite_self]
  exact congrFun z i

lemma sign (b : ∀ r∈S,m.Valid r) (k : RingHom.ker φ=equationsOf S)
    (g : Ruler.Straight S) (j : ∀ r∈S, shape t a r) :
    ∃ d : ℝ, (d=a ∨ d= -a) ∧
      φ ∘ RatioVertex.other t position=φ (sc d) • (φ ∘ arm t position) := by
  have h := RatioVertex.squares t φ
  dsimp only at h
  obtain ⟨c,hc⟩:=Symmetry.Gram.Coordinates.proportional (up b k g t)
    (h.1.trans_ne (pow_ne_zero _ (Place.radius φ _)))
  have z:=h.2.1
  rw [hc,mul_dot,dot_mul,h.1,RatioTrace.scale b k j,mul_pow,←mul_assoc,←sq] at z
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀
      (pow_ne_zero _ (Place.radius φ _)) z) with h|h
  · exact ⟨a,Or.inl rfl,h ▸ hc⟩
  refine ⟨-a,Or.inr rfl,?_⟩
  rw [map_neg,map_neg,←h,hc]

end
end Three.RatioEuler
