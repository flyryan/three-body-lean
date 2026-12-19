module

public import Oar.Select
public import Shadow.Newton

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

/-- One fixed spatial reflection or half-turn at all times. -/
def Directional (m : ι → ℝ) (I : Set ℝ) (q v : ℝ → Row ι ℝ) :=
  ∃ (σ : Equiv.Perm ι) (x : V ℝ) (e : Bool), x ⬝ᵥ x=1 ∧ (∃ i,σ i≠i) ∧
    Function.Involutive σ ∧ (∀ i, m (σ i)=m i) ∧
      ∀ t∈I,Linked σ x e (q t) ∧ Linked σ x e (v t)

omit [Fintype ι] in
lemma return_link (π : Label ≃ ι) {τ : Equiv.Perm Four.Label} {e : Bool}
    (h : Linked τ x e (u ∘ π)) : Linked (π.symm.trans (τ.trans π)) x e u := by
  intro i j
  simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using
    h (π.symm i) (π.symm j)

theorem direction (N : 3 < Fintype.card ι)
    (s : Separate m I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (w : breakUp m u) : Directional m I q v := by
  by_cases n : 4 < Fintype.card ι
  · obtain ⟨σ,x,a,b,d,_,h,_,f⟩ := Shadow.half_turn n s e np w
    exact ⟨σ,x,false,h,d,a,b,f⟩
  obtain ⟨π,k⟩ := four_labels (by omega) w
  have p : ¬Plane I (fun t=>q t ∘ π) := by
    rintro ⟨z,c,g⟩
    exact np ⟨z,c,fun t ht i j=>by simpa using g t ht (π.symm i) (π.symm j)⟩
  obtain ⟨τ,d,x,a,h,t,b⟩ := Horizon.moving_plane (transfer π s) (e.mono fun _ r=>r.slice π) p k
  refine ⟨π.symm.trans (τ.trans π),x,d,t,?_,?_,?_,fun t ht=>
    ⟨return_link π (b t ht).1,return_link π (b t ht).2⟩⟩
  · obtain ⟨i,z⟩ := a.moved
    exact ⟨π i,by simpa using z⟩
  · intro j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,a.twice,Equiv.apply_symm_apply]
  intro j
  simpa only [Equiv.trans_apply,Function.comp_apply,Equiv.apply_symm_apply] using h (π.symm j)

lemma turn {G : ℝ} (N : 3 < Fintype.card ι) (hG : 0<G)
    (s : Separate (fun i=>G*m i) I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (w : breakUp (fun i=>G*m i) u) : Directional m I q v := by
  obtain ⟨σ,x,d,n,l,a,r,b⟩ := direction N s e np w
  exact ⟨σ,x,d,n,l,a,fun i=>mul_left_cancel₀ hG.ne' (r i),b⟩

end Oar
