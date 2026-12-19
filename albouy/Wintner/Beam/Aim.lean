module

public import Beam.Invariance
public import Beam.Volume
public import Beam.FlatTail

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

lemma long (n : Net m u L x) (s : Separate m I q v u) (l : Gives m q u b)
    (h : ∀ᶠ t in atTop,leanOn (q t)) {r d : ℝ}
    (e : ∀ i,u i ⬝ᵥ y=r) (f : ∀ i,u i ⬝ᵥ z=d)
    (cy : L.Holds (angle b y)) (cz : L.Holds (angle b z))
    (nz : area L.o L.a L.c (angle b y) (angle b z)≠0) (i : ι) :
    Tendsto (fun t=>L.err (angle (q t) x) i) atTop (𝓝 0) := by
  have a (i : ι) : Tendsto (fun t=>angle (atScale q t) x i - (0:ℝ)) atTop
      (𝓝 (angle u x i)) := by
    simp only [sub_zero]
    exact limit_dot (tendsto_pi_nhds.mp s.limit i) x
  have b₁ (i : ι) : Tendsto (fun t=>angle (q t) y i-t*r) atTop (𝓝 (angle b y i)) :=
    l.normal_limit e i
  have b₂ (i : ι) : Tendsto (fun t=>angle (q t) z i-t*d) atTop (𝓝 (angle b z i)) :=
    l.normal_limit f i
  have c := area_limit (o:=L.o) (r:=L.a) (c:=L.c) b₁ b₂
  have g := (((short n s l e cy i).mul (area_limit (o:=L.o) (r:=L.a) (c:=L.c) a b₂)).sub
    ((short n s l f cz i).mul (area_limit (o:=L.o) (r:=L.a) (c:=L.c) a b₁))).div c nz
  rw [zero_mul,zero_mul,sub_zero,zero_div] at g
  refine g.congr' ?_
  filter_upwards [h,eventually_gt_atTop 0,c.eventually (isOpen_ne.mem_nhds nz)] with t p u w
  have j : angle (atScale q t) x=t⁻¹ • angle (q t) x := by
    funext i
    simp only [angle,atScale,Pi.smul_apply,smul_dotProduct]
  rw [Pi.div_apply,div_eq_iff w,j,←transfer p L x y z i u]

lemma Net.fixed (n : Net m u L x) : L.res u=0 := by
  rw [L.fixed]
  intro i
  rw [n.line,n.line L.a L.o,n.line L.c L.o,smul_smul,smul_smul,←add_smul,
    n.first.diff i L.o,L.o₁,L.o₂,sub_zero,sub_zero,mul_comm _ (L.p i),mul_comm _ (L.r i)]

lemma vanishing (n : Net m u L x) (s : Separate m I q v u) (l : Gives m q u b)
    (h : ∀ᶠ t in atTop,leanOn (q t)) {r d : ℝ}
    (e : ∀ i,u i ⬝ᵥ y=r) (f : ∀ i,u i ⬝ᵥ z=d)
    (cy : L.Holds (angle b y)) (cz : L.Holds (angle b z))
    (nz : area L.o L.a L.c (angle b y) (angle b z)≠0) (axis : Ortho x y z) :
    Tendsto (fun t=>L.res (q t)) atTop (𝓝 0) := by
  have small {y : V ℝ} {r : ℝ} (e : ∀ i,u i ⬝ᵥ y=r) (a : L.Holds (angle b y)) (i : ι) :
      Tendsto (fun t=>L.err (angle (q t) y) i) atTop (𝓝 0) := by
    refine ((short n s l e a i).div_atTop tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact mul_div_cancel_left₀ _ ht.ne'
  apply tendsto_pi_nhds.mpr
  intro i
  have k := ((((long n s l h e f cy cz nz i).smul_const x).add
    ((small e cy i).smul_const y)).add ((small f cz i).smul_const z))
  rw [zero_smul,zero_smul,zero_smul,zero_add,zero_add] at k
  exact k.congr (fun t=>by rw [←L.drop,←L.drop,←L.drop,←axis.resolve])

end Beam
