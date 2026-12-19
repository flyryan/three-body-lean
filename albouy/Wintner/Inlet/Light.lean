module

public import Inlet.Law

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
def Lit {ι : Type} (R : Graph) (c : ℝ) (p : ℤ) (a : ι→bk) (b : ι→cz) :=
  ∀ i, Signal R c p (a i) (b i)

namespace Lit
variable {f a w : ve} {U V' W' : vz}
variable (d : Route α (denom h) R)
include d

lemma dot (j : Lit R c c₁ f U) (k : Lit R c c₂ a V') :
    Signal R c (c₁+c₂) (f ⬝ᵥ a) (U ⬝ᵥ V') := by
  simp only [Matrix.vec3_dotProduct]
  exact (((j 0).mul d (k 0)).add d ((j 1).mul d (k 1))).add d ((j 2).mul d (k 2))

lemma cross (j : Lit R c c₁ f U) (k : Lit R c c₂ a V') :
    Lit R c (c₁+c₂) (f ⨯₃ a) (U ⨯₃ V') := by
  intro i
  fin_cases i
  · exact ((j 1).mul d (k 2)).sub d ((j 2).mul d (k 1))
  · exact ((j 2).mul d (k 0)).sub d ((j 0).mul d (k 2))
  exact ((j 0).mul d (k 1)).sub d ((j 1).mul d (k 0))

lemma det (j : Lit R c c₁ f U) (k : Lit R c c₂ a V') (l : Lit R c c₃ w W') :
    Signal R c (c₁+(c₂+c₃)) (tri f a w) (tri U V' W') := j.dot d (k.cross d l)

variable {C' D' : ι→cz} {K' : ι→ι→cz}

omit [Fintype ι] in
lemma trim (j : Lit R c c₁ C C') (σ : Label→ι) :
    Lit R c c₁ (cut σ C) (cut σ C') :=
  fun i=>(j (σ i.succ)).sub d (j (σ 0))

lemma action (j : Lit R c c₁ C C') (w : ∀ i j, Signal R c c₂ (K i j) (K' i j)) :
    Lit R c (c₂+c₁) (sheet K C) (sheet K' C') :=
  fun i=>Signal.sum d (fun k _=>(w i k).mul d ((j k).sub d (j i)))

omit [Fintype ι] in
lemma add (j : Lit R c c₁ C C') (k : Lit R c c₁ D D') : Lit R c c₁ (C+D) (C'+D') :=
  fun i=>(j i).add d (k i)

omit [Fintype ι] d in
lemma bump (j : Lit R c c₁ C C') (e : c₁<c₂) : Lit R c c₂ C 0 :=
  fun i=>(j i).bump e

lemma nat (n : ℕ) : Signal R c 0 n n := by
  simpa using Signal.lit (c:=c) d (n:ℝ)

end Lit

end Inlet
