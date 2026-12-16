module

public import ThreeBody.SpatialWeighSolve

/-! # Exact recovery of both right triangles and a rejected example -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

open ThreeBody.Release hiding distances
open Sides
variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}


namespace Rational

def first : Data := (5,3,4)
def firstRate : Data := (-259/300,-134/125,-157/250)
def second : Data := (85,36,77)
def secondRate : Data := (-1129661/20027700,-624493/4913000,-904646/30092125)

lemma first_result : run first firstRate = .solved (3,4,5) := by
  norm_num [run,valid,good,first,firstRate,read,adjusted,one,entry]

lemma second_result : run second secondRate = .solved (36,77,85) := by
  norm_num [run,valid,good,second,secondRate,read,adjusted,one,entry]

lemma zero_result : run first (0,0,0) = .impossible := by
  norm_num [run,valid,good,first,read,adjusted,one,entry]

theorem zero_impossible {G : ℝ} (hg : 0 < G) :
    ¬ ∃ M : Masses, M.G=G ∧ Fits M (5,3,4) (0,0,0) := by
  have h := sound first (0,0,0) hg
  rw [zero_result] at h
  simpa [first,lift] using h.2

theorem all_first (M : Masses) :
    Fits M (lift first) (lift firstRate) ↔ Parameters M = (3,4,5) := by
  have h := sound first firstRate one_pos
  rw [first_result] at h
  simpa [lift] using h.2.2 M

theorem all_second (M : Masses) :
    Fits M (lift second) (lift secondRate) ↔ Parameters M = (36,77,85) := by
  have h := sound second secondRate one_pos
  rw [second_result] at h
  simpa [lift] using h.2.2 M

end Rational

end ThreeBody.Space.Weighing
