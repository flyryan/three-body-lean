module

public import Sill.Orthogonal

@[expose] public section
noncomputable section
namespace Sill
open Set Filter Topology Polynomial

open Four hiding gap
open Tilt hiding pairs
open Horizon hiding cut Ready grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r : ℝ} {i j : ι}
open Sail
variable {g : Profile} {n : V ℝ}
open Shadow
open Tide hiding link
open Reef Foam

local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))
local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {c : ℝ} {R : Graph}
variable {α : ℂ} {h : Profile} {F H : bk}
variable {J : Row ι ℂ} {A B : ℂ} {N : ℕ}
variable {c₁ c₂ c₃ : ℤ}
local notation "ve" => (V bk)
local notation "vz" => (V cz)
variable {L : Grid ι} {k a : ℝ}
open Wake
open Inlet Shoal Loom
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {f w t : ps} {p : ℤ}
variable {Z T U : ι→ℝ} {i' j' : ι} {P : ι→ι→ℝ}
variable {t' : ℝ}
local notation "AX" => site m u x
local notation "AY" => site m u y
local notation "UX" => angle u x
local notation "UY" => angle u y
variable {s : ℝ}
def diagonal (P Q : ι→ι→ℝ) := fun i j=>P i j*Q i j

omit [Fintype ι] in
lemma even_diag (p : even P) {Q : ι→ι→ℝ} (q : even Q) : even (diagonal P Q) :=
  fun i j=>by rw [diagonal,p i j,q i j];rfl

lemma pieces (S : Finset ℝ) (w : ∀ i j,slope X Z i j∈S) (i j : ι) :
    (∑ r∈S, band m u X Z g r i j)=stripe m u g i j := by
  rw [sum_eq_single_of_mem (slope X Z i j) (w i j)]
  · simp [band,cell,stripe,mul_ite]
  intro b _ e
  simp [band,cell,Ne.symm e]

lemma project_sum (m : ι→ℝ) (u : Row ι ℝ) (Y : ι→ℝ) (g : Profile)
    (P : ι→ι→ℝ) (S : Finset ℝ) (w : ∀ i j,slope X Z i j∈S) (i : ι) :
    (∑ r∈S, flow m (diagonal (band m u X Z g r) P) Y i) =
      flow m (diagonal (stripe m u g) P) Y i := by
  simp only [flow,diagonal]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←sum_mul,←mul_sum,←sum_mul,pieces S w]

lemma link_sum (m : ι→ℝ) (u : Row ι ℝ) (Y : ι→ℝ) (g : Profile)
    (P : ι→ι→ℝ) (S : Finset ℝ) (w : ∀ i j,slope X Z i j∈S) :
    (∑ r∈S, link m X (flow m (diagonal (band m u X Z g r) P) Y)) =
      link m X (flow m (diagonal (stripe m u g) P) Y) := by
  simp only [link]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←mul_sum,project_sum m u Y g P S w]


variable (d : Deck m u b L x y z k a)
include d

lemma close_band (l : mixed g) (c : ∑ i,m i*Z i=0) (o : link m Z AY=0)
    (v : even P)
    (w : ∀ r, L.Holds (flow m (diagonal (band m u AX Z g r) P) AY))
    (b : link m AX (flow m (diagonal (stripe m u g) P) AY)=0) (r : ℝ) :
    axial AY (flow m (diagonal (band m u AX Z g r) P) AY) := by
  have a := around d
  apply along_axis a (even_diag (band_even _ _ _ _ _ _) v) (w r)
  have distinct (t : ℝ) (e : link m Z AX ≠ t*link m AX AX) :
      link m AX (flow m (diagonal (band m u AX Z g t) P) AY)=0 := by
    apply off_axis a c o (even_diag (band_even _ _ _ _ _ _) v) _ (w t) e
    intro i j f
    exact on_band d l (left_ne_zero_of_mul f)
  by_cases e : link m Z AX = r*link m AX AX
  · let S := insert r (Finset.univ.image (fun ij : ι×ι=>slope AX Z ij.1 ij.2))
    have h : ∀ i j,slope AX Z i j∈S :=
      fun i j=>by apply Finset.mem_insert_of_mem;exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
    have z := link_sum m u AY g P S h
    rw [sum_eq_single_of_mem r (mem_insert_self _ _),b] at z
    · exact z
    intro t _ v
    apply distinct
    rw [e]
    exact fun m=>v (mul_right_cancel₀ a.positiveX.ne' m.symm)
  exact distinct r e

end Sill
