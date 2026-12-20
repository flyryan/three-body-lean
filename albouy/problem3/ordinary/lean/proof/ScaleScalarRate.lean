import ScaleScalarForce

/-! Algebraic representatives of physical rates on every Newtonian arc. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial
variable {K : Subfield ℝ} {α : Type} {m : Data} {e : Edge} {n : ℕ} {c : Fin n → ℝ}
open Sampled

theorem block_mem (i : Fin n) {f : MvPolynomial Symbols ℝ}
    (b : f ∈ over K Symbols) : block i f ∈ over K (Sampled.Var n) := by
  refine over_induction b (A:=fun f => block i f ∈ over K (Sampled.Var n)) ?_ ?_ ?_ ?_ ?_
  · intro x u; rw [block,eval₂Hom_C];exact const_mem u
  · intro j; rw [block,eval₂Hom_X'];exact var_mem _ _
  · intro _ _ _ _ p q; rw [map_add];exact add_mem p q
  · intro _ _ p; rw [map_neg];exact neg_mem p
  · intro _ _ _ _ p q; rw [map_mul];exact mul_mem p q

theorem letter (b : Mass K m) (a : ∀ i, c i ∈ K) (j : Sampled.Var n) :
    ∃ g ∈ over K (Sampled.Var n), Sampled.represents m c (X j) g := by
  rcases j with _|⟨i,k⟩
  · exact ⟨1,one_mem _,variable_rate m c none⟩
  obtain ⟨f,hf,e⟩ := b.generator k
  refine ⟨block i f * C (c i),mul_mem (block_mem i hf) (const_mem (a i)),?_⟩
  intro I p v u s t w
  have l : m.Valid (readings p v s c t i) :=
    ⟨u.apart _ (w i),u.center _ (w i),u.velocity _ (w i)⟩
  have h := variable_rate m c (some (i,k)) u s t w
  have g := DFunLike.congr_fun (component (t:=t) i _ l) f
  rw [RingHom.comp_apply,RingHom.comp_apply,e] at g
  have d : watch p v s c t (rate m c (some (i,k))) =
      watch p v s c t (block i f*C (c i)) := by
    rw [rate,map_mul,map_mul,watch,read i _ l,←g]
  rw [←d]
  exact h

end
end Three.ScaleScalar
