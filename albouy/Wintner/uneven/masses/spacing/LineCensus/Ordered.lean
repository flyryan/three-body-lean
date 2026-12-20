module

public import LineCensus.Projection
public import EqualStep.Criterion

@[expose] public section
noncomputable section
namespace LineCensus
open Four Tilt Horizon Compass Set Filter Topology
open scoped Matrix Classical

open Beam
variable {m X : Label→ℝ} {u : Row Label ℝ} {σ : Equiv.Perm Label}
  {x : V ℝ} {G κ : ℝ}

def Mirror (X : Label→ℝ) : Prop := ∀ i j,X (EqualStep.flip i)-X (EqualStep.flip j)=X j-X i
def PairedOrder (m : Label→ℝ) : Prop := m 0=m 3 ∧ m 1=m 2

lemma identify (s : StrictMono X) (f : ∃ i,σ i≠i)
    (w : ∀ i j,|X (σ i)-X (σ j)|=|X i-X j|) : σ=EqualStep.flip ∧ Mirror X := by
  have c (i j : Label) : (X (σ i)-X (σ j))^2=(X i-X j)^2 := by
    rw [←sq_abs (X (σ i)-X (σ j)),w,sq_abs]
  have h (i j : Label) : (X (σ j)-X (σ i))*(X (σ 1)-X (σ 0))=(X j-X i)*(X 1-X 0) := by
    linear_combination (c j 0+c i 1-c j 1-c i 0)/2
  have pos (i j : Label) (a : i<j) :
      0<(X (σ j)-X (σ i))*(X (σ 1)-X (σ 0)) := by
    rw [h]
    exact mul_pos (sub_pos.mpr (s a)) (sub_pos.mpr (s (by decide)))
  have z : X (σ 1)-X (σ 0)<0 := by
    by_contra! t
    have k : StrictMono σ:=fun i j a=>s.lt_iff_lt.mp
      (sub_pos.mp (pos_of_mul_pos_left (pos i j a) t))
    obtain ⟨i,b⟩:=f
    exact b (congrFun k.eq_id i)
  have k : StrictMono (fun i=>(σ i).rev) := by
    intro i j a
    apply Fin.rev_lt_rev.mpr
    apply s.lt_iff_lt.mp
    exact sub_neg.mp (neg_of_mul_pos_left (pos i j a) z.le)
  have e : σ=EqualStep.flip := by
    apply Equiv.ext
    intro i
    simpa [EqualStep.flip] using congrArg Fin.rev (congrFun k.eq_id i)
  refine ⟨e,?_⟩
  intro i j
  rw [←e]
  have v:=w 1 0
  rw [abs_of_neg z,abs_of_pos (sub_pos.mpr (s (by decide)))] at v
  apply mul_right_cancel₀ (sub_pos.mpr (s (show (0:Label)<1 by decide))).ne'
  linear_combination h i j - (X (σ i)-X (σ j))*v

theorem moves_iff (l : Line x u) (e : x ⬝ᵥ x=1) (s : StrictMono (angle u x)) :
    Moves m u ↔ PairedOrder m ∧ Mirror (angle u x) := by
  constructor
  · rintro ⟨π,⟨i,h⟩,a,d⟩
    have f:=identify s (σ:=π) ⟨i,fun k=>h (congrArg u k)⟩
      (fun i j=>by simpa only [span l e] using d i j)
    rw [f.1] at a
    exact ⟨EqualStep.pair_iff.mp a,f.2⟩
  rintro ⟨a,z⟩
  refine ⟨EqualStep.flip,⟨0,fun h=>?_⟩,EqualStep.pair_iff.mpr a,fun i j=>?_⟩
  · exact (by decide : EqualStep.flip 0≠0) (s.injective
      (congrArg (fun y:V ℝ=>y ⬝ᵥ x) h))
  rw [span l e,span l e,z,abs_sub_comm]

end LineCensus
