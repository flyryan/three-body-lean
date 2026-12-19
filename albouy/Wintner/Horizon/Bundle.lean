module

public import Horizon.Germ

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

lemma free_rows (C : Clock) (m : Label → ℝ) (w : tri x y z≠0) :
    Axis.NoRelation C.tick (fixedB C m y) (sweep C m x z) := by
  intro c e d b a
  rw [sweep_sum] at a
  simp only [fixedB,moment_center C.embed c _ _ d] at a b
  have l := congrArg C.tick a
  rw [map_add,C.tick.leibniz,const_motion C c e,const_motion C c e,
    parameter_one,smul_zero,smul_eq_mul,mul_one,zero_add,zero_add,map_zero] at l
  rw [l,mul_zero,add_zero] at a
  exact independent C.embed c w d a b l

lemma Marks.axis (h : Marks m u x y z k) (C : Clock) :
    Axis.Full C.tick (C.embed ∘ m) (fixedB C m y) (sweep C m x z) := by
  have mc (x : V ℝ) :
      ∑ i,(C.embed ∘ m) i * fixedB C m x i =0 := by
    simpa only [map_sum,map_mul,map_zero,Function.comp_apply,fixedB] using
      congrArg C.embed (beam_center h.mass x)
  have orth (t : V ℝ) (a : overlap m y t=0) :
      ∑ i,(C.embed ∘ m) i * fixedB C m y i * fixedB C m t i=0 := by
    simpa only [map_sum,map_mul,map_zero,Function.comp_apply,fixedB,overlap] using
      congrArg C.embed a
  refine ⟨fun i => inert _ _,fun i => inert _ _,fun i =>
    ((map_ne_zero_iff C.embed C.embed.injective).mpr (h.mass i).ne'),?_,mc _,?_,?_,
    free_rows _ _ h.basis⟩
  · have n : y≠0 := fun e => h.basis (by simp [tri,e])
    have d := (map_ne_zero_iff C.embed C.embed.injective).mpr (beam_square h.mass n).ne'
    simpa only [Axis.normB,Function.comp_apply,fixedB,map_sum,map_mul,map_pow] using d
  · rw [sweep_sum,mc,mc,mul_zero,zero_add]
  · rw [sweep_sum,orth _ h.perpendicular,orth _ h.ortho,mul_zero,zero_add]

lemma germ_gap (C : Clock) (m : Label → ℝ) (x : V ℝ) (i j : Label) :
    fixedB C m x j - fixedB C m x i=C.embed (jump x i j) := by
  rw [fixedB,fixedB,←map_sub,beam_gap]

lemma fixed_ne (C : Clock) (m : Label → ℝ) :
    fixedB C m y i≠fixedB C m y j ↔ jump y i j≠0 := by
  rw [ne_comm,←sub_ne_zero,germ_gap,map_ne_zero_iff _ C.embed.injective]

lemma changes (C : Clock) (m : Label → ℝ) :
    Axis.Moving C.tick (fixedB C m y) (sweep C m x z) i j ↔
    jump y i j≠0 ∧ jump z i j≠0 := by
  simp only [Axis.Moving,sweep,tick_line]
  exact and_congr (fixed_ne _ _) (fixed_ne _ _)

end Horizon
