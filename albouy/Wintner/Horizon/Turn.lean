module

public import Horizon.Compass

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
  {u b : Row Label ℝ} {n x y : V ℝ}

lemma Separate.flat (s : Separate m I q v u) (h : ∀ᶠ t in atTop, Flat (q t)) :
    Flat u := by
  have k : Continuous (fun a : Row Label ℝ => (base a).det) := by
    simp only [Matrix.det_fin_three,base,Matrix.of_apply,Pi.sub_apply]
    fun_prop
  have v := (k.tendsto u).comp s.limit
  exact flat_iff.mpr (tendsto_nhds_unique v (tendsto_const_nhds.congr' (by
    filter_upwards [h] with t l using (flat_iff.mp (l.scaled t⁻¹)).symm)))

theorem Separate.compass (s : Separate m I q v u) (l : Gives m q u b) (z : ¬ Plane I q)
    (h : ∀ᶠ t in atTop, Flat (q t))
    (g : tri (row u x) (row u y) (row (force m u) x)≠0) :
    ∃ x y n r k, Compass m u b x y n r k := by
  obtain ⟨o,e,t⟩ := s.flat h
  let n := Tilt.unit o
  have a : row u n=0 := by
    rw [show n=(len o)⁻¹ • o from rfl,row_scale,row_iff.mpr t,smul_zero]
  have f : n ⬝ᵥ n=1 := unit_one e
  have w : n≠0 := fun b => zero_ne_one (by rwa [b,zero_dotProduct] at f)
  obtain ⟨d,k,v,p,j⟩ := s.mode_at l a w z h g
  obtain ⟨x₀,y₀,r,T,P,X,Y,Z⟩ := base_change f a j k p
  refine ⟨x₀,y₀,n,r,k,T,a,P,v.symm.trans X,Y,Z,?_⟩
  intro g hg mg
  have e : tri (row u x₀) (row u d) (row (force m u) x₀)≠0 := by
    rw [X,tri_mul₂]
    exact mul_ne_zero P.ne' Z
  obtain ⟨c,kc⟩ := s.spectrum l h a v p e hg mg
  rw [X,act_scale,smul_comm c] at kc
  exact ⟨c,smul_right_injective _ P.ne' kc⟩

end Horizon
