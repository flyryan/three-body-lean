module

public import Beam.Radial
public import Beam.Third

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

variable {k : ι → ι → ℝ} {r : ℝ}

def interaction (m : ι → ℝ) (u : Row ι ℝ) (f : ι → ℝ) (i j : ι) :=
  m j * (len (u j-u i))⁻¹^3 * (f j-f i)

def bend (m : ι → ℝ) (u : Row ι ℝ) (k : ι → ι → ℝ) (f : ι → ℝ) (i : ι) :=
  ∑ j, pc (interaction m u f i j)*inverse (k i j)^3

lemma tide_head (s : Separate m I q v u) (l : Gives m q u b) (a : Aligned m u k)
    (e : ∀ i,u i ⬝ᵥ y=r) (i : ι) :
    Head (tide m q y r i) (bend m u k (angle b y) i) := by
  refine head_sum Finset.univ (f:=fun t j => m j * (len (atScale q t j-atScale q t i))⁻¹^3 *
    (height q y r j t-height q y r i t)) (p:=fun j =>
    pc (interaction m u (angle b y) i j)*inverse (k i j)^3) ?_
  intro j _
  have k' := ((head_const (m j)).mul ((inv_head s a i j).pow 3)).mul
    ((s.normal_head l e j).sub (s.normal_head l e i))
  convert k' using 1
  simp only [interaction,angle,map_mul,map_pow,map_sub]
  ring

lemma cut_bend (s : Separate m I q v u) (l : Gives m q u b) (a : Aligned m u k)
    (e : ∀ i,u i ⬝ᵥ y=r) (σ : Label → ι) :
    Leads (fun t => t^3 • row (force m (q t) ∘ σ) y)
      (cut σ (bend m u k (angle b y))) := by
  intro i
  refine ((tide_head s l a e (σ i.succ)).sub (tide_head s l a e (σ 0))).congr ?_
  filter_upwards [eventually_gt_atTop 0] with t p
  simp only [Pi.smul_apply,smul_eq_mul,row_entry',Function.comp_apply]
  rw [←vertical_force m q y r (σ i.succ) p,←vertical_force m q y r (σ 0) p]
  field_simp

lemma law (s : Separate m I q v u) (l : Gives m q u b)
    (h : ∀ᶠ t in atTop,leanOn (q t)) (a : Aligned m u k)
    {d : ℝ} (e : ∀ i,u i ⬝ᵥ y=r) (f : ∀ i,u i ⬝ᵥ z=d) (σ : Label → ι) (x : V ℝ) :
    tri (constV (cut σ (angle u x))) (cut σ (bend m u k (angle b y)))
      (constV (cut σ (angle b z))) +
    tri (constV (cut σ (angle u x))) (constV (cut σ (angle b y)))
      (cut σ (bend m u k (angle b z)))=0 := by
  obtain ⟨P,hp⟩ := cut_acc s σ x
  obtain ⟨B,hb⟩ := cut_normal_speed s l e σ
  obtain ⟨C,hc⟩ := cut_normal_speed s l f σ
  simp only [←slice]
  refine reduced_head (cut_pos s σ x) (cut_normal s l e σ) (cut_normal s l f σ)
    (cut_speed s σ x) hb hc hp (cut_bend s l a e σ) (cut_bend s l a f σ) ?_
  filter_upwards [vanish s h σ x y z,eventually_gt_atTop 0] with t w p
  rw [show atScale q t ∘ σ=t⁻¹ • (q t ∘ σ) by rfl,row_scale_left,scale _ _ _ _ _ _ _ _ _ p,w,
    mul_zero]

end Beam
