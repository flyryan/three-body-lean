module

public import Beam.Pluck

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

variable {r : ℝ}

lemma lead_vector (s : Separate m I q v u) (i : ι) :
    Leads (fun t => atScale q t i) (ribbon (u i) (force m u i)) := by
  intro j
  simpa only [ribbon,Pi.sub_apply,constV,Pi.smul_apply,smul_eq_mul,mul_comm px] using s.lead i j

lemma cut_pos (s : Separate m I q v u) (σ : Label → ι) (x : V ℝ) :
    Leads (fun t => row (atScale q t ∘ σ) x)
      (ribbon (row (u ∘ σ) x) (row (force m u ∘ σ) x)) := by
  intro i
  have k := ((lead_vector s (σ i.succ)).offset (lead_vector s (σ 0))).dot (constant_leads x)
  simp only [row_entry,Function.comp_apply,ribbon,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,constV,
    sub_dotProduct,map_sub]
  simp only [ribbon,sub_dotProduct,smul_dotProduct,smul_eq_mul,const_dot] at k
  convert k using 1
  ring

lemma cut_speed (s : Separate m I q v u) (σ : Label → ι) (x : V ℝ) :
    Leads (fun t => row (v t ∘ σ) x) (constV (row (u ∘ σ) x)) := by
  have a (j : ι) : Leads (fun t => v t j) (constV (u j)) := s.speed j
  intro i
  have k := ((a (σ i.succ)).offset (a (σ 0))).dot (constant_leads x)
  rw [sub_dotProduct,const_dot,const_dot,←map_sub] at k
  simpa only [row_entry',Function.comp_apply,sub_dotProduct,constV] using k

lemma cut_normal (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ i, u i ⬝ᵥ y=r) (σ : Label → ι) :
    Leads (fun t => row (q t ∘ σ) y) (constV (row (b ∘ σ) y)) := by
  intro i
  have k := s.normal_head l e
  have g := (k (σ i.succ)).sub (k (σ 0))
  simp only [height,sub_sub_sub_cancel_right,←map_sub] at g
  simpa only [constV,row_entry',Function.comp_apply] using g

lemma cut_normal_speed (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ i, u i ⬝ᵥ y=r) (σ : Label → ι) :
    ∃ w, Leads (fun t => t^2 • row (v t ∘ σ) y) w := by
  choose w f using fun j : ι => Head.exists_head
    (show Full (fun t => t^2*vert v y r j t) from
      fun n => (s.normal l e j).weighted (s.tides (s.heights l e n) j))
  refine ⟨cut σ w,fun i => ?_⟩
  have g := (f (σ i.succ)).sub (f (σ 0))
  simpa only [cut,vert,←mul_sub,sub_sub_sub_cancel_right,row_entry',Function.comp_apply,
    Pi.smul_apply,smul_eq_mul] using g

lemma cut_acc (s : Separate m I q v u) (σ : Label → ι) (x : V ℝ) :
    ∃ p, Leads (fun t => t^2 • row (force m (q t) ∘ σ) x) p := by
  choose w h using fun i j => Head.exists_head
    (show Full (fun t => force m (atScale q t) i j) from fun k => (s.forces k i j).ready)
  have a (i : ι) : Leads (fun t => force m (atScale q t) i) (w i) := h i
  refine ⟨cut σ (fun i => w i ⬝ᵥ constV x), fun i => ?_⟩
  refine (((a (σ i.succ)).dot (constant_leads x)).sub
    ((a (σ 0)).dot (constant_leads x))).congr ?_
  filter_upwards [eventually_gt_atTop 0] with t p
  have d (j : ι) : force m (atScale q t) j=t^2 • force m (q t) j := by
    funext l
    rw [Pi.smul_apply,smul_eq_mul,←force_scale q m j l p]
    field_simp
  simp only [row_entry',Function.comp_apply,d,Pi.smul_apply,smul_eq_mul,smul_dotProduct,mul_sub]

end Beam
