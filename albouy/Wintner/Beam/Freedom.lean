module

public import Beam.Project

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Chords Finset
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}

variable {a o c : ι}

lemma common (s : Separate m I q v u) (g : Gives m q u b) (p : Plane I q) :
    ∃ n : V ℝ,n≠0 ∧ (∀ i j,(u i-u j) ⬝ᵥ n=0) ∧ ∀ i j,(b i-b j) ⬝ᵥ n=0 := by
  obtain ⟨x,w,t⟩ := p
  have z {r : ℝ → Row ι ℝ} {l : Row ι ℝ}
      (f : Tendsto r atTop (𝓝 l))
      (e : ∀ t∈I,∀ i j,(r t i-r t j) ⬝ᵥ x=0) : ∀ i j,(l i-l j) ⬝ᵥ x=0 := by
    intro i j
    have m := (tendsto_pi_nhds.mp f i).sub (tendsto_pi_nhds.mp f j)
    exact tendsto_nhds_unique (limit_dot m x)
      (tendsto_const_nhds.congr' (s.late.mono fun t h => (e t h i j).symm))
  have a : ∀ i j,(u i-u j) ⬝ᵥ x=0 := by
    apply z s.limit
    intro k e i j
    rw [atScale,Pi.smul_apply,Pi.smul_apply,←smul_sub,smul_dotProduct,t k e,smul_zero]
  refine ⟨x,w,a,z g.tend ?_⟩
  intro k e i j
  have d (l : ι) : u l ⬝ᵥ x=u i ⬝ᵥ x := sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans (a l i))
  rw [corrected,Pi.add_apply,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,
    Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,add_sub_add_comm,sub_sub_sub_comm,
    ←smul_sub,←smul_sub,add_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,t k e,
    a,sub_dotProduct,along_force d,along_force d,sub_zero,smul_zero,smul_zero,sub_zero,add_zero]

lemma no_plane (p : Design m X Y a o c) (t : ℝ)
    (s : Separate m I q v (speed (cast X Y t)))
    (l : Gives m q (speed (cast X Y t)) (start X Y)) : ¬Plane I q := by
  intro h
  obtain ⟨n,k,w,g⟩ := common s l h
  obtain ⟨ax,ay,bx,by0,cx,cy⟩ := p.normalized
  have e := w a o
  have f := g a o
  have j := g c o
  simp [start,speed,cast,ax,ay,bx,by0,cx,cy] at e f j
  apply k
  ext i
  fin_cases i
  · exact f
  · exact j
  exact e

end Beam
