module

public import Loom.Sheets

@[expose] public section
noncomputable section
namespace Loom
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
open Ridge
variable {L : Grid ι} {k a : ℝ} {h : Profile} {W : Row ι ℝ} {Z : ι→ℝ}

open Wake
variable {P : ι→ι→ℝ} {T : ι→ℝ}

def spike (i : ι) := fun j=>if j=i then (1:ℝ) else 0

lemma spike_link (m X : ι→ℝ) (i : ι) : link m X (spike i)=m i*X i := by
  simp [link,spike]

lemma spike_flow (m : ι→ℝ) (P : ι→ι→ℝ) (e : i≠j) :
    flow m P (spike j) i=m j*P i j := by
  simp [flow,spike,e]

/-- Off the diagonal, a symmetric system which sends the orthogonal
complement of a vector into its span has a special dyadic form. -/
theorem rank_two (p : ∀ i,0<m i) (w : ∃ i,Y i≠0) (f : even P)
    (h : ∀ V,link m Y V=0 → axial Y (flow m P V)) :
    ∃ A : ι→ℝ,∀ i j,i≠j → A i*Y j+Y i*A j=P i j := by
  let b := link m Y Y
  have u : b≠0 := (link_pos p w).ne'
  let z := flow m P Y
  let r := link m z Y
  refine ⟨fun i=>z i/b-Y i*r/(2*b^2),?_⟩
  intro i j e
  let t := m j*Y j/b
  have k : t*b=m j*Y j := div_mul_cancel₀ _ u
  have o : link m Y (spike j-t • Y)=0 := by
    rw [link_sub,spike_link,←k];exact sub_self _
  obtain ⟨α,a⟩ := h _ o
  have q : α*b=m j*z j-t*r := by
    have s := symmetry f m Y (spike j-t • Y)
    rw [link_comm m (spike j-t • Y), link_sub, spike_link] at s
    rw [←show link m Y (flow m P (spike j-t • Y))=m j*z j-t*r from s]
    simp only [b,link,a,mul_left_comm (_ * Y _) α,←mul_sum]
  have l := a i
  rw [flow_sub,spike_flow m P e] at l
  change m j*P i j-t*z i=α*Y i at l
  apply mul_left_cancel₀ (mul_ne_zero u (p j).ne')
  field_simp
  linear_combination -2*b^2*l-2*b*z i*k-2*b*Y i*q+2*Y i*r*k

end Loom
