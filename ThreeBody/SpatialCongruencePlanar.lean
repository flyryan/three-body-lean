module

public import ThreeBody.SpatialCongruenceThird

/-! # Two planar motions that first separate at the third derivative -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

open Sides.Exact

/-- Keeping every relative vector in the xy-plane suffices. -/
lemma xy (h : a P 2 = 0) (k : b P 2 = 0) (u : a V 2 = 0) (v : b V 2 = 0) :
    Planar P V := by
  let S := LinearMap.ker (EuclideanSpace.proj (𝕜:=ℝ) (2 : Fin 3)).toLinearMap
  have hs : S ≠ ⊤ := by
    intro e
    have : (!₂[0,0,1] : E) ∈ S := e.symm ▸ Submodule.mem_top
    change (1:ℝ) = 0 at this
    exact one_ne_zero this
  have hd : Module.finrank ℝ S < 3 := by
    have hh := Submodule.finrank_lt hs
    simpa using hh
  exact ⟨S,Nat.le_of_lt_succ hd,h,k,u,v⟩

def leftVel : List3 := ((0,0,0),(0,1,0),(-2,0,0))
def rightVel : List3 := ((0,0,0),(0,-1,0),(2,0,0))

theorem reverse_spin : Exact.run right leftVel right rightVel = .ok (some 3) := by
  norm_num [Exact.run,valid,result,compareData,Sides.equal,Sides.Exact.terms,Sides.Exact.products,Sides.Exact.dot,right,leftVel,rightVel]

theorem planar_sharp (M : Masses) :
    Planar (Exact.lift right) (Exact.lift leftVel) ∧ Planar (Exact.lift right) (Exact.lift rightVel) ∧
    ∃ D F f g, MaximalFlight M (Exact.lift right) (Exact.lift leftVel) D f ∧
      MaximalFlight M (Exact.lift right) (Exact.lift rightVel) F g ∧ Observations 2 f g ∧
      ¬Observations 3 f g ∧ ¬History D F f g := by
  obtain ⟨D,F,f,g,H,K,_,hn,h⟩ := run_ok M reverse_spin
  refine ⟨?_,?_,D,F,f,g,H,K,h 2 (by decide),hn,fun e => hn (e.tests H 3)⟩ <;>
    apply xy <;> norm_num [a,b,Exact.lift,Exact.vec,ThreeValues.map,right,leftVel,rightVel]

end ThreeBody.Space.Congruence
