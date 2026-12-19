module

public import Beam.Launch
public import Beam.Freedom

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

omit [Fintype ι] in
lemma stage (h : Model u a o c X Y) : leanOn u := by
  obtain ⟨A,B,w⟩ := h.placed
  have g : ∃ n : V ℝ,n ≠ 0 ∧ A ⬝ᵥ n=0 ∧ B ⬝ᵥ n=0 := by
    by_cases e : A=0
    · obtain ⟨n,p,t⟩ := normal_one B
      exact ⟨n,p,by rw [e,zero_dotProduct],t⟩
    exact normal_two e B
  obtain ⟨n,p,f,g⟩ := g
  refine ⟨n,p,fun i j=>?_⟩
  rw [w,add_dotProduct,smul_dotProduct,smul_dotProduct,f,g,smul_zero,smul_zero,add_zero]

lemma preserve (p : Design m X Y a o c) (t : ℝ)
    (s : Separate m I q v (speed (cast X Y t)))
    (l : Gives m q (speed (cast X Y t)) (start X Y)) :
    ∀ y∈I, Model (q y) a o c X Y ∧ Model (v y) a o c X Y := by
  let L : Grid ι := ⟨o,a,c,X,Y,p.normalized.1,p.normalized.2.1,p.normalized.2.2.2.2.1,
    p.normalized.2.2.2.2.2,p.normalized.2.2.1,p.normalized.2.2.2.1⟩
  have base := (L.fixed _).mpr (launch_model p t)
  have begin := (L.fixed _).mpr p.beginning.1
  have inv : ∀ W : Row ι ℝ,L.res W=0 → L.res (force m W)=0 :=
    fun W h=>(L.fixed _).mpr (p.closed ((L.fixed _).mp h))
  have h := (L.res.continuous.tendsto _).comp l.tend
  simp only [Function.comp_def,corrected,map_add,map_sub,map_smul,begin,base,
    inv _ base,smul_zero,sub_zero,add_zero] at h
  obtain ⟨T,w⟩ := eventually_atTop.1 (lock s base inv h)
  obtain ⟨d,hd,lt⟩ := (s.late.and (eventually_gt_atTop T)).exists
  refine p.propagate s.run hd ((L.fixed _).mp (w d lt.le)) ((L.fixed _).mp ?_)
  have z : HasDerivAt (fun _ : ℝ=> (0:Row ι ℝ)) (L.res (v d)) d :=
    (L.res.hasFDerivAt.comp_hasDerivAt d (s.run.first d hd)).congr_of_eventuallyEq
      ((lt_mem_nhds lt).mono fun j l => (w j l.le).symm)
  exact z.unique (hasDerivAt_const _ _)

end Beam
