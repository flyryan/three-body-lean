module

public import Oar.Frame

@[expose] public section
noncomputable section
namespace Oar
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a a₁ b₁ c d : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {l j' i' o : ι}

namespace Mode

variable (p : Mode m u b L x y z k a c)
include p


lemma different : ∃ i j,angle u y i≠angle u y j := by
  by_contra! h
  apply p.base
  rw [area,h L.a L.o,h L.c L.o]
  ring

lemma level_rate : k<0 ∧ ∀ i,angle (force m u) y i=k*level m (angle u y) i := by
  obtain ⟨i,j,w⟩ := p.different
  let P : Face ι := fun _ _=>True
  have d : actOn m u P (angle u y)=angle (force m u) y := by
    funext i
    simp only [actOn,sliceSum,P,ite_true]
    exact congrFun (Sail.image m u y) i
  have v (a b : ι) :
      angle (force m u) y a-angle (force m u) y b=k*(angle u y a-angle u y b) := by
    simpa only [zero_mul,zero_add] using p.rate a b
  have e : Ridge.Linear (angle u y) (actOn m u P (angle u y)) := by rw [d]; exact ⟨k,v⟩
  obtain ⟨r,q,t⟩ := e.negative (fun _ _=>Iff.rfl) p.pitch.mass p.pitch.disjoint (i:=i) (j:=j)
    (show P i j from trivial) w
  rw [d] at t
  have b := v i j
  rw [t,t,←mul_sub,diff] at b
  rw [←mul_right_cancel₀ (sub_ne_zero.mpr w) b]
  exact ⟨q,t⟩

lemma unequal : a≠k := by
  intro e
  subst a
  let Y := angle u y
  let X := angle u x
  let R := (∑ i,m i*Y i)/(∑ i,m i)
  let A := angle (force m u) x
  let T := A L.o-c*(Y L.o-R)-k*X L.o
  have t (i : ι) : A i=c*(Y i-R)+k*X i+T := by
    dsimp only [A,T,Y,X]
    linear_combination p.pitch.second i L.o
  have h : ∑ i,m i*(Y i-R)^2=0 := by
    apply mul_left_cancel₀ p.pitch.tilt
    rw [mul_zero,←neg_zero,←torque m u x y 0 R,←sum_neg_distrib]
    have b : ∑ i,m i*(Y i-R)*T=0 := by
      rw [←sum_mul]
      exact mul_eq_zero_of_left (at_mean p.pitch.mass Y L.o) T
    rw [←sub_zero (∑ i, -(m i*((angle u x i-0)*angle (force m u) y i-
      (angle u y i-R)*angle (force m u) x i))),←b,←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [p.level_rate.2 i,b]
    change c * (m i * (Y i-R)^2) =
      -(m i*((X i-0)*(k*(Y i-R))-(Y i-R)*A i))-m i*(Y i-R)*T
    rw [t];ring
  have z (i : ι) : Y i=R := by
    have g := (sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (p.pitch.mass j).le (sq_nonneg _))).mp h i
      (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp g).resolve_left (p.pitch.mass i).ne'))
  obtain ⟨i,j,w⟩ := p.different
  exact w ((z i).trans (z j).symm)

end Mode

end Oar
