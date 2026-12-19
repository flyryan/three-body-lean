module

public import Inlet.Highest

@[expose] public section
noncomputable section
namespace Inlet
open Set Filter Topology Polynomial

open Four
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
open Tide Reef Foam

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
variable {a b' c' l j k : ι → bk} {T : ι → ι → bk}
variable {X₀ Y₀ Z₀ X₁ Y₁ Z₁ : ι→cz} {U V' : ι→ι→cz}
variable (d : Route α (denom h) R)
include d

lemma jerk_limit (sa : Lit R c 0 a X₀) (sl : Lit R c 0 l X₁)
    (sp : ∀ i j, Signal R c 3 (K i j) (U i j))
    (st : ∀ i j, Signal R c 5 (T i j) (V' i j)) :
    Lit R c 5 (sheet T a+sheet K l) (sheet V' X₀) := by
  have z := (sl.action d sp).bump (c₂:=5) (by decide)
  simpa only [add_zero] using (sa.action d st).add d z

lemma leading_law (sa : Lit R c 0 a X₀) (sb : Lit R c 0 b' Y₀) (sc : Lit R c 0 c' Z₀)
    (sl : Lit R c 0 l X₁) (sj : Lit R c 0 j Y₁) (sk : Lit R c 0 k Z₁)
    (sp : ∀ i j, Signal R c 3 (K i j) (U i j))
    (st : ∀ i j, Signal R c 5 (T i j) (V' i j))
    (e : combo bx σ a b' c' l j k K T=0) :
    weighted 0 (cut σ X₀) (cut σ Y₀) (cut σ Z₀) (cut σ X₁) (cut σ Y₁) (cut σ Z₁)
      0 0 0 (cut σ (sheet V' X₀)) (cut σ (sheet V' Y₀)) (cut σ (sheet V' Z₀)) = 0 :=
  highest d (sa.trim d σ) (sb.trim d σ) (sc.trim d σ)
    (sl.trim d σ) (sj.trim d σ) (sk.trim d σ)
    ((sa.action d sp).trim d σ) ((sb.action d sp).trim d σ) ((sc.action d sp).trim d σ)
    ((jerk_limit d sa sl sp st).trim d σ) ((jerk_limit d sb sj sp st).trim d σ)
    ((jerk_limit d sc sk sp st).trim d σ) e

omit d in
lemma isolate {F : Type} [CommRing F] [IsDomain F]
    {σ : Label→ι} {X₀ Y₀ Z₀ X₁ Y₁ Z₁ : ι→F} {T : ι→ι→F} {r s : F}
    (e : weighted 0 (cut σ X₀) (cut σ Y₀) (cut σ Z₀) (cut σ X₁) (cut σ Y₁) (cut σ Z₁)
      0 0 0 (cut σ (sheet T X₀)) (cut σ (sheet T Y₀)) (cut σ (sheet T Z₀)) = 0)
    (a : ∀ i j, X₀ i-X₀ j=r*(X₁ i-X₁ j)) (b : ∀ i j, Y₀ i-Y₀ j=s*(Y₁ i-Y₁ j))
    (c : ∀ i j, Z₀ i-Z₀ j=Y₁ i-Y₁ j) (l : Z₁=0) (n : r≠0) :
    tri (cut σ X₁) (cut σ Y₁) (cut σ (sheet T Y₁))=0 := by
  have ca : cut σ X₀=r • cut σ X₁ := funext fun i=>a _ _
  have cb : cut σ Y₀=s • cut σ Y₁ := funext fun i=>b _ _
  have cc : cut σ Z₀=cut σ Y₁ := funext fun i=>c _ _
  have s₁ : sheet T Y₀=s • sheet T Y₁ := by
    rw [sheet_shift T (Y:=s • Y₁) (fun i j=>by simp only [b,Pi.smul_apply,smul_eq_mul,mul_sub])]
    simpa using sheet_scale T Y₁ 1 s
  have s₂ : cut σ Z₁=0 := by subst Z₁;ext;simp [Beam.cut]
  rw [ca,cb,cc,s₂,s₁,sheet_shift T c,cut_scale] at e
  have p := weighted_restrict (r • cut σ X₁) (cut σ Y₁) (cut σ X₁)
    0 0 0 (cut σ (sheet T X₀)) (cut σ (sheet T Y₁)) s
  rw [zero_add,cycle _ _ (0 : V F),cycle _ (0 : V F),tri_zero,mul_zero,zero_add,
    tri_mul₁,e] at p
  exact (mul_eq_zero.mp p.symm).resolve_left n

end Inlet
