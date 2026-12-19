module

public import Beam.Chart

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
variable {L : Grid ι} {Y : ι → ℝ} {W : Row ι ℝ}

lemma constant_inverse (r : ℝ) :
    PowerSeries.constantCoeff (inverse r)=1 := by
  simpa [factor] using congrArg PowerSeries.constantCoeff (reciprocal_all r)

lemma value_bend (m : ι → ℝ) (u : Row ι ℝ) (k : ι → ι → ℝ) (Y : ι → ℝ) (i : ι) :
    PowerSeries.constantCoeff (bend m u k Y i) =
      ∑ d∈slopes k, group m u k d Y i := by
  rw [recover]
  simp [map_sum,constant_inverse]

lemma Net.terminal (n : Net m u L x) (s : Separate m I q v u) (l : Gives m q u b)
    {r : ℝ} (e : ∀ i,u i ⬝ᵥ y=r) (a : L.Holds (angle b y)) :
    ∃ P : ι → ℝ,L.Holds P ∧ ∀ i,Tendsto (tide m q y r i) atTop (𝓝 (P i)) := by
  let k := rel (angle u x) (angle (force m u) x)
  refine ⟨fun i=>∑ d∈slopes k,group m u k d (angle b y) i,?_,fun i => ?_⟩
  · have g := Grid.collection (f:=fun d=>group m u k d (angle b y))
      (S:=slopes k) (fun _ h=>n.projection a h) (fun _=>1)
    simpa only [mul_one] using g
  simpa only [value_bend] using (tide_head s l (n.line.aligned n.apart m) e i).lim

omit [Fintype ι] in
lemma err_limit {f : ℝ → ι → ℝ} {Y : ι → ℝ} (w : L.Holds Y)
    (d : ∀ i,Tendsto (fun t=>f t i) atTop (𝓝 (Y i))) (i : ι) :
    Tendsto (fun t=>L.err (f t) i) atTop (𝓝 0) := by
  rw [←w i]
  exact (((d i).sub (d L.o)).sub (((d L.a).sub (d L.o)).mul_const _)).sub
    (((d L.c).sub (d L.o)).mul_const _)

end Beam
