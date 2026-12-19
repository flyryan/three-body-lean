module

public import Shoal.Separate
public import Loom.Given

@[expose] public section
noncomputable section
namespace Shoal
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
variable {L : Grid ι} {k a : ℝ}
open Wake
open Inlet
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {f w t : ps} {p : ℤ}
variable {P : ι→ι→ℝ}

lemma complex_to_real
    (e : Coherent (Inlet.cast X) (Inlet.cast Y)
      (fun ij=> ((m ij.2:ℂ)*(P ij.1 ij.2:ℂ))))
    (σ : Label→ι) : tri (cut σ X) (cut σ Y) (cut σ (Loom.flow m P Y))=0 := by
  apply Complex.ofReal_injective
  simpa only [tri,Matrix.vec3_dotProduct,cross_apply,Matrix.cons_val,Beam.cut,Inlet.cast,sheet,
    Loom.flow,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sum,
    Complex.ofReal_zero] using e σ

lemma detect (hx : L.Holds X) (hy : L.Holds Y) (k : area L.o L.a L.c X Y≠0)
    (e : Coherent (Inlet.cast X) (Inlet.cast Y)
      (fun ij=> ((m ij.2:ℂ)*(P ij.1 ij.2:ℂ)))) :
    L.Holds (Loom.flow m P Y) := by
  intro i
  have q := Beam.relation L X Y (Loom.flow m P Y) i
  rw [hx i,hy i,zero_mul,zero_mul,sub_zero,zero_add,complex_to_real e] at q
  exact (mul_eq_zero.mp q).resolve_right k

def respects (m : ι→ℝ) (u : Row ι ℝ) (g h : Profile) (α : ℂ) (J : Row ι ℂ)
    (P : ι→ι→ℝ) :=
  (∀ i j,tag m u i j≠g → P i j=0) ∧
  ∀ i j p q,tag m u i j=g → tag m u p q=g →
    mark m u α J i j=mark m u α J p q →
    mark m u α (Inlet.embed (dye m u h)) i j=mark m u α (Inlet.embed (dye m u h)) p q →
    P i j=P p q

lemma convert_weight (d : Layered m u x y b g h α J) (e : respects m u g h α J P) :
    Coherent (Inlet.cast (angle u x)) (Inlet.cast (angle u y))
      (fun ij=> (m ij.2:ℂ)*↑(Loom.stone u ij.1 ij.2*P ij.1 ij.2)) := by
  let B := mark m u α (Inlet.embed (dye m u h))
  let A := mark m u α J
  let Match := fun a b t=> ∃ i j,tag m u i j=g ∧ A i j=a ∧ B i j=b ∧ P i j=t
  let φ := fun a b=> if h : ∃ t, Match a b t then (h.choose:ℂ) else (0:ℂ)
  convert d.isolate φ using 1
  funext ij
  rcases ij with ⟨i,j⟩
  dsimp only
  split
  next l =>
    have v : ∃ t, Match (A i j) (B i j) t := ⟨P i j,i,j,l,rfl,rfl,rfl⟩
    obtain ⟨p,q,o,f,t,w⟩ := v.choose_spec
    have n := e.2 p q i j o l f t
    have u : φ (A i j) (B i j)=↑(P i j) := by
      rw [show φ (A i j) (B i j)=(v.choose:ℂ) from dite_eq_left v,←w,n]
    change _ = _ * φ (A i j) (B i j)
    rw [u]
    simp only [Loom.stone,grav,Complex.ofReal_mul,mul_assoc]
  next l => rw [e.1 i j l,mul_zero,Complex.ofReal_zero,mul_zero]

lemma Layered.ruling (d : Layered m u x y b g h α J) (w : Deck m u b L x y z k a)
    (e : respects m u g h α J P) :
    L.Holds (Loom.flow m (fun i j=>Loom.stone u i j*P i j) (angle u y)) :=
  detect w.hX w.hY w.base (convert_weight d e)

end Shoal
