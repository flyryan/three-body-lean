module

public import Shadow.Columns
public import Shadow.Offset

@[expose] public section
noncomputable section
namespace Shadow
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

lemma ribs (x : V ℝ) (σ : Label→ι) :
    cut σ (shifted m u x)=ribbon (cut σ (angle u x)) (cut σ (angle (force m u) x)) := by
  funext i
  simp only [shifted,Beam.cut,col,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ribbon,constV,map_sub]
  ring

omit [Fintype ι] in
lemma end_plane (e : ∀ᶠ t in atTop,leanOn (q t)) (σ : Label→ι) (x y z : V ℝ) :
    ∀ᶠ t in atTop, tri (row (atScale q t ∘ σ) x) (row (atScale q t ∘ σ) y)
      (row (q t ∘ σ) z)=0 := by
  filter_upwards [e] with t w
  have f (a : V ℝ) : row (atScale q t ∘ σ) a=t⁻¹ • row (q t ∘ σ) a :=
    row_scale_left (q t ∘ σ) a t⁻¹
  rw [f,f,tri_mul₁,tri_mul₂,(w.slice σ).vanish,mul_zero,mul_zero]

open Ridge
variable (p : Crown.Frame m u b x y z k)
include p

lemma second_rib (σ : Label→ι) :
    cut σ (shifted m u y)=(1-px*pc k) • constV (cut σ (angle u y)) := by
  rw [ribs,p.rate.read]
  simp only [zero_smul,zero_add,ribbon_multiple]

lemma normal_level (o i : ι) : u i ⬝ᵥ z=u o ⬝ᵥ z :=
  sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans (p.plane i o))

variable (d : Duo m I q v q' v' u b b') (g : ∀ i,b' i ⬝ᵥ z=b i ⬝ᵥ z)
include d g

lemma position_rank (σ : Label→ι) :
    let D := cut σ (angle (b-b') y)
    let T := cut σ (angle u y)
    tri D (cut σ (angle u x)) T=0 ∧ tri D (cut σ (angle (force m u) x)) T=0 := by
  have h := ((d.row_pos x σ).det (d.row_pos y σ)
    (d.row_normal (normal_level p (σ 0)) g σ)).zero
      (end_plane d.flat σ x y z) (end_plane d.flat' σ x y z)
  have f := congrArg snd h
  rw [couple_det,snd_zero,shared p.tilt σ,second_rib p σ,tri_mul₂,diag3,mul_zero,zero_add,
    show ∀ a b : V ps,tri a b 0=0 by simp [tri],add_zero,anti1,neg_eq_zero,ribs,
    ribbon,tri_sub₂,tri_mul₂,const_tri,const_tri] at f
  obtain ⟨a,l⟩ := strip f
  exact ⟨a,PowerSeries.C_injective (l.trans (map_zero _).symm)⟩

lemma position_linear : Ridge.Linear (angle u y) (angle (b-b') y) := by
  obtain ⟨σ,h⟩ := p.out
  exact Ridge.rank h (fun s=>(position_rank p d g s).1) (position_rank p d g σ).2

end Shadow
