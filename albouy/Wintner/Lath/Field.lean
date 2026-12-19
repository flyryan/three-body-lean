module

public import Lath.Read

@[expose] public section
noncomputable section
namespace Lath
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
open Pier
variable {m X Y Z T W : Label→ℝ} {i j : Label} {P : Label→Label→ℝ}
  {L : Grid Label}
variable {u b : Row Label ℝ} {x y z : V ℝ} {k a : ℝ} {g : Profile}
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}
variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

def entry (m T W : Label→ℝ) (q : ℝ→Row Label ℝ) (t : ℝ) :=
  coeff m T (flow m (stone (atScale q t)) W)

def band (m T X Y Z : Label→ℝ) (q : ℝ→Row Label ℝ) : Block :=
  ⟨entry m T X q,entry m T Y q,entry m T Z q⟩

lemma split_heads (s : Separate m I q v u) (T : Label→ℝ) (i : Label) :
    Head (fun t=> flow m (stone (atScale q t)) T i)
      (∑ g∈bins m u, invr g^3 * pc (rows m u g T i)) := by
  rw [←recover_sheet m u (fun g=>invr g^3)]
  exact sheet_head (d:=fun t=>Sail.grav m (atScale q t))
    (D:=gather m u (fun g=>invr g^3)) (f:=fun _=>T) (predict s)
    (fun i=>head_const (T i)) i

lemma entry_head (s : Separate m I q v u) (T W : Label→ℝ) :
    Head (entry m T W q) (∑ g∈bins m u,invr g^3*pc (coeff m T (rows m u g W))) := by
  have p := (head_sum univ (f:=fun t i=>m i*T i*flow m (stone (atScale q t)) W i)
    (p:=fun i=>pc (m i*T i) * ∑ g∈bins m u,invr g^3 * pc (rows m u g W i))
    (fun i _=> (head_const _).mul (split_heads s W i))).mul
    (head_const (link m T T)⁻¹)
  unfold entry coeff
  simp only [div_eq_mul_inv]
  convert p using 1
  · rfl
  simp only [link,_root_.map_mul,map_sum,mul_sum,sum_mul]
  rw [sum_comm (s:=bins m u)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intros
  ring

lemma entry_zero (s : Separate m I q v u) (f : Frame m X Y Z L)
    (k : ∀ g∈bins m u,L.Holds (rows m u g W)) : Head (entry m Z W q) 0 := by
  have h := entry_head s Z W
  rwa [sum_eq_zero (fun g q=>by rw [f.lacks (k g q),map_zero,mul_zero])] at h

end Lath
