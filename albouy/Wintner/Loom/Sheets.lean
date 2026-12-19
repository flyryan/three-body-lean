module

public import Wake.Answer
public import Tack.Answer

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

def link (m : ι→ℝ) (X Y : ι→ℝ) := ∑ i,m i*X i*Y i
def flow (m : ι→ℝ) (P : ι→ι→ℝ) (X : ι→ℝ) := fun i=> ∑ j, m j*P i j*(X j-X i)
def even (P : ι→ι→ℝ) := ∀ i j,P i j=P j i
def axial (Y Z : ι→ℝ) := ∃ c : ℝ, ∀ i, Z i=c*Y i

lemma link_comm (m : ι→ℝ) (X Y : ι→ℝ) : link m X Y=link m Y X := by
  unfold link
  apply sum_congr rfl
  intros
  ring

lemma link_pos (p : ∀ i,0<m i) (w : ∃ i,Y i≠0) : 0<link m Y Y := by
  obtain ⟨j,r⟩ := w
  apply sum_pos' _ ⟨j,mem_univ _,?_⟩
  · intro i _
    rw [mul_assoc,←sq]
    exact mul_nonneg (p i).le (sq_nonneg _)
  rw [mul_assoc,←sq]
  exact mul_pos (p j) (sq_pos_of_ne_zero r)

lemma axial.link_mul (p : axial Y Z) (m X : ι→ℝ) (q : link m X Y=0) :
    link m X Z=0 := by
  obtain ⟨c,p⟩ := p
  unfold link at *
  simp only [p,mul_left_comm (_ * X _) c,←mul_sum,q,mul_zero]

lemma link_sub (m T X Y : ι→ℝ) (s : ℝ) :
    link m T (X-s • Y)=link m T X-s*link m T Y := by
  simp only [link,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
    mul_left_comm (_ * T _) s,sum_sub_distrib,←mul_sum]

lemma flow_sub (m : ι→ℝ) (P : ι→ι→ℝ) (X Y : ι→ℝ) (s : ℝ) (i : ι) :
    flow m P (X-s • Y) i=flow m P X i-s*flow m P Y i := by
  simp only [flow,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intros
  ring

lemma symmetry (t : even P) (m X Y : ι→ℝ) :
    link m X (flow m P Y)=link m Y (flow m P X) := by
  let f (i j : ι) := m i*X i*(m j*P i j*Y j)
  rw [show link m X (flow m P Y)=
    ∑ i,∑ j,(f i j-m i*X i*(m j*P i j*Y i)) by
      simp only [link,flow,f,mul_sum,mul_sub]]
  simp only [sum_sub_distrib]
  rw [sum_comm (f:=f)]
  simp only [link,flow,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold f
  rw [t j i]
  ring

end Loom
