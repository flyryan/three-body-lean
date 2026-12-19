module

public import Oar.Axes
public import Horizon.Skew
public import Horizon.History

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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a c : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {o : ι}

set_option maxHeartbeats 1600000 in
omit [Fintype ι] in
lemma distinct_four (w : tri (cut σ X) (cut σ Y) (cut σ Z)≠0) : Function.Injective σ := by
  intro i j hi
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    apply False.elim
    apply w
    norm_num [tri,Matrix.vec3_dotProduct,cross_apply,Matrix.vecHead,Matrix.vecTail,Beam.cut] at hi ⊢
    rw [hi]
    ring

lemma reorder {α : Type} [Fintype α] (π : α ≃ ι) :
    force (m ∘ π) (u ∘ π)=force m u ∘ π := by
  funext i
  exact π.sum_comp (fun j=> (m j * (len (u j-u (π i)))⁻¹ ^ 3) • (u j-u (π i)))

lemma transfer {α : Type} [Fintype α] (π : α ≃ ι) (s : Separate m I q v u) :
    Separate (m ∘ π) I (fun t=>q t ∘ π) (fun t=>v t ∘ π) (u ∘ π) := by
  have k : Continuous (fun b : Row ι ℝ => b ∘ π) := by
    exact continuous_pi fun i=>continuous_apply _
  refine ⟨⟨fun i=>s.run.mass _,s.run.open_time,s.run.interval,
    fun t ht i j a=>s.run.apart t ht _ _ (π.injective.ne a),
    fun t ht=>hasDerivAt_pi.mpr fun i=>hasDerivAt_pi.mp (s.run.first t ht) (π i),?_⟩,s.late,fun i j a=>s.away _ _ (π.injective.ne a),
    (k.tendsto u).comp s.limit⟩
  intro t ht
  rw [reorder]
  exact hasDerivAt_pi.mpr fun i=>hasDerivAt_pi.mp (s.run.second t ht) (π i)

lemma four_labels (N : Fintype.card ι=4) (w : breakUp m u) :
    ∃ π : Label ≃ ι,Changes (m ∘ π) (u ∘ π) := by
  obtain ⟨σ,x,y,a⟩ := w
  have h : Function.Bijective σ :=
    (Fintype.bijective_iff_injective_and_card σ).mpr ⟨distinct_four a,by simp [N,Four.Label]⟩
  let π := Equiv.ofBijective σ h
  refine ⟨π,x,y,?_⟩
  rw [reorder,slice,slice,slice]
  exact a

end Oar
