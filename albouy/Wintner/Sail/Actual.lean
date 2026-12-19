module

public import Sail.Splay

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}

open Chords
variable {a o c : ι}

omit [Fintype ι] in
lemma rank_two (p : Design m X Y a o c) (t : ℝ) (e : 0<r) :
    ¬Straight (splay (Beam.cast X Y t) Y r) := by
  obtain ⟨ax,ay,bx,by0,cx,cy⟩ := p.normalized
  rintro ⟨v,_,g⟩
  obtain ⟨l,h⟩ := g a o
  obtain ⟨u,w⟩ := g c o
  have A := congrFun h 2
  have B := congrFun h 0
  have E := congrFun w 0
  simp [splay,Beam.cast,ax,ay,bx,by0,cx,cy] at A B E
  rcases B.symm with _|_
  · simp_all
  · simp_all

lemma free_plane (p : Design m X Y a o c) (t : ℝ) (e : 0<r)
    (s : Separate m I q v (splay (Beam.cast X Y t) Y r))
    (l : Gives m q (splay (Beam.cast X Y t) Y r) (transverse_start (Beam.cast X Y t))) :
    ¬Plane I q := by
  intro g
  obtain ⟨n,k,w,h⟩ := common s l g
  obtain ⟨ax,ay,bx,by0,cx,cy⟩ := p.normalized
  have f := w a o
  have d := w c o
  have j := h a o
  simp [splay,transverse_start,Beam.cast,ax,ay,bx,by0,cx,cy] at f d j
  have g₀ : n 0=0 := by
    rw [f,mul_zero,add_zero] at d
    exact (mul_eq_zero.mp d).resolve_left e.ne'
  apply k
  ext i
  fin_cases i
  · exact g₀
  · exact j
  exact f

omit [Fintype ι] in
lemma positions (p : Design m X Y a o c) (t r : ℝ) :
    Model (splay (Beam.cast X Y t) Y r) a o c X Y ∧
    Model (transverse_start (Beam.cast X Y t)) a o c X Y := by
  obtain ⟨ax,ay,bx,by0,cx,cy⟩ := p.normalized
  constructor <;> intro i <;> funext j <;> fin_cases j <;>
    simp [splay,transverse_start,Beam.cast,ax,ay,bx,by0,cx,cy] <;> ring

lemma preserve (p : Design m X Y a o c)
    (s : Separate m I q v u) (l : Gives m q u b)
    (f : Model u a o c X Y) (g : Model b a o c X Y) :
    ∀ y∈I, Model (q y) a o c X Y ∧ Model (v y) a o c X Y := by
  let L : Grid ι := ⟨o,a,c,X,Y,p.normalized.1,p.normalized.2.1,p.normalized.2.2.2.2.1,
    p.normalized.2.2.2.2.2,p.normalized.2.2.1,p.normalized.2.2.2.1⟩
  have base := (L.fixed _).mpr f
  have begin := (L.fixed _).mpr g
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

end Sail
