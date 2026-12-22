import RigidityProjection

/-! Positive lengths, Newtonian inverse cubes and differentiation of their defining relations. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D : E → E}
  {a b c d u v s t : E} {Q A U W : Idx → E} {f r j : Edge → E}
open Axial Ruler Sphere
variable {i k : Edge}


structure Newton (m : Data) (g : ℝ →+* E) (Q : Idx → E) (r f : Edge → E) : Prop where
  triangle : Ruler.x Q ×₃ Ruler.y Q≠0
  length : ∀ i, square Q i=r i^2
  positive : ∀ i, 0<r i
  inverse : ∀ i, f i*r i^3=g m.G

namespace Newton
variable (w : Newton m g Q r f)
include w

omit [IsStrictOrderedRing E] in
lemma live (i : Edge) : f i≠0 :=
  left_ne_zero_of_mul ((w.inverse i).trans_ne ((map_ne_zero_iff g g.injective).mpr m.hG.ne'))

lemma distinct (i : Edge) : B i Q ⋆₃ B i Q≠0 :=
  (w.length i).trans_ne (pow_ne_zero _ (w.positive i).ne')

lemma same {i j : Edge} (e : f i=f j) : r i=r j := by
  apply (pow_left_inj₀ (w.positive i).le (w.positive j).le (by decide : 3≠0)).mp
  apply mul_left_cancel₀ (w.live i)
  rw [w.inverse,e,w.inverse]

lemma rate (d : Delta g D) (e : D ∘ Q=W) (i : Edge) :
    D (f i)= -(3*radial (B i Q) (B i W))*f i := by
  apply inverse_rate (w.distinct i) d.law _ (w.length i) (d.fixed m.G)
    (w.inverse i) (w.positive i).ne'
  rw [Stretch.diffB d.law,e]

lemma equal_change {i j : Edge} (d : Law D) (e : D ∘ Q=W) (t : f i=f j) :
    work Q W i=work Q W j := by
  have h : square Q i=square Q j := by rw [w.length,w.length,w.same t]
  have k := congrArg D h
  unfold square at k
  rw [dif_sq d,dif_sq d,Stretch.diffB d,Stretch.diffB d,e] at k
  exact mul_left_cancel₀ two_ne_zero k

lemma common_length (t : ∀ i j, f i=f j) (d : Law D) (e : D ∘ Q=W)
    (o : Sphere.spin m g Q W=0) : ∃ a : E, W=a • Q := by
  refine ⟨radial (B .x Q) (B .x W),homothety w.triangle o ?_⟩
  intro i
  change work Q W i=_*square Q i
  rw [w.equal_change d e (t i .x),show square Q i=square Q .x by
    rw [w.length,w.length,w.same (t i .x)]]
  exact (radial_mul (w.distinct .x) _).symm

end Newton

end
end Three.Rigidity
