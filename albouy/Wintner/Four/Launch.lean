module

public import Four.Equations
public import Tilt.Existence

/-! Realization on a small open collision-free interval. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt Set Filter Topology
open scoped Matrix
variable {ι : Type} [Fintype ι]

theorem open_apart {q : ℝ → Row ι ℝ} {u : ℝ} (h : Apart (q u)) (c : ContinuousAt q u) :
    ∀ᶠ t in 𝓝 u, Apart (q t) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases n : i=j
  · exact Eventually.of_forall fun _ e => (e n).elim
  have g := ((continuousAt_pi.mp c i).ne_iff_eventually_ne (continuousAt_pi.mp c j)).mp (h i j n)
  exact g.mono fun _ e _ => e

omit [Fintype ι] in
theorem open_wide {q : ℝ → Row ι ℝ} {u : ℝ} (h : Wide (q u)) (c : ContinuousAt q u) :
    ∀ᶠ t in 𝓝 u, Wide (q t) := by
  obtain ⟨i,j,k,a⟩ := h
  have d := continuousAt_pi.mp c
  exact ((cont_cross ((d j).sub (d i)) ((d k).sub (d i))).eventually_ne a).mono
    fun _ g => ⟨i,j,k,g⟩

theorem launch {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    (x y : Row ι ℝ) (hx : Apart x) (hn : Wide x) :
    ∃ I q v, (0:ℝ) ∈ I ∧ Physical m I q v ∧ q 0 = x ∧ v 0 = y ∧
      ∀ t ∈ I, Wide (q t) := by
  obtain ⟨z,hz,a,ha,d⟩ :=
    (law m (x:=(x,y)) hx).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let q := fun t => (z t).1
  let v := fun t => (z t).2
  have eq : q 0 = x := congrArg Prod.fst hz
  have vel : v 0 = y := congrArg Prod.snd hz
  let J := Ioo (0-a) (0+a)
  have h : (0:ℝ) ∈ J := ⟨by linarith,by linarith⟩
  have cq : ContinuousAt q 0 := (d 0 h).continuousAt.fst
  have u := open_apart (q:=q) (u:=0) (eq.symm ▸ hx) cq
  have np := open_wide (q:=q) (u:=0) (eq.symm ▸ hn) cq
  have l : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ J ∧ Apart (q t) ∧ Wide (q t) :=
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds h)).and (u.and np)
  obtain ⟨r,s,mem,g⟩ := mem_nhds_iff_exists_Ioo_subset.mp l
  refine ⟨Ioo r s,q,v,mem,⟨hm,isOpen_Ioo,isPreconnected_Ioo,fun _ e => (g e).2.1,?_,?_⟩,
    eq,vel,fun _ e => (g e).2.2⟩
  · intro t e
    exact (ContinuousLinearMap.fst ℝ (Row ι ℝ) (Row ι ℝ)).hasFDerivAt.comp_hasDerivAt t (d _ (g e).1)
  · intro t e
    exact (ContinuousLinearMap.snd ℝ (Row ι ℝ) (Row ι ℝ)).hasFDerivAt.comp_hasDerivAt t (d _ (g e).1)

theorem dot_deriv {a : ℝ → V ℝ} {b : V ℝ} {u : ℝ} (h : HasDerivAt a b u) (n : V ℝ) :
    HasDerivAt (fun t => a t ⬝ᵥ n) (b ⬝ᵥ n) u := by
  have g (i) := (hasDerivAt_pi.mp h i).mul_const (n i)
  simp only [Matrix.vec3_dotProduct]
  exact ((g 0).add (g 1)).add (g 2)

theorem Plane.vel {m : ι → ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {u : ℝ}
    (p : Plane I q) (s : Physical m I q v) (hu : u ∈ I) :
    ∃ n : V ℝ, n ≠ 0 ∧ ∀ i j, (q u i-q u j) ⬝ᵥ n = 0 ∧ (v u i-v u j) ⬝ᵥ n = 0 := by
  obtain ⟨n,nn,h⟩ := p
  refine ⟨n,nn,fun i j => ⟨h u hu i j,?_⟩⟩
  have d := hasDerivAt_pi.mp (s.first u hu)
  apply (dot_deriv ((d i).sub (d j)) n).unique
  exact (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    ((s.open_time.eventually_mem hu).mono fun t ht => h t ht i j)

end Four
