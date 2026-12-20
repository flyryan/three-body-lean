module

public import LineSeries.Span
public import LineSeries.Weight

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

open IsLocalRing
variable {A : ValuationSubring ℝ}
variable {μ X : Vec ℝ} {j₂ j₃ l a b t p g : ℝ} {b' t' p' : F} {d : Seed A}
local notation "X₀" => (sites j₂ j₃)
local notation "T₀" => (EqualStep.shape 1 t)


variable {x e u z : A} {r : ℝ}

/-- Reparametrize by the nonzero common scale, allowing part of the pitch to
live in the fixed seed. This part is zero when the shear is nonzero. -/
lemma real_data (h : d.map A.subtype=template μ X₀ (baseEdges X₀) l b t r)
    (w : PlaceScale A a (p-r) g x e u z) :
    Encodes ((d.change x e u z).map A.subtype) μ j₂ j₃ l
      (A.subtype e*a) b (A.subtype e*1) (A.subtype e*t) (A.subtype e*p) ((A.subtype e*g)^2) := by
  rw [Seed.change_map,h,w.scale,w.pitch,w.trans]
  let c := A.subtype e
  have t₀ : EqualStep.shape (A.subtype e*1) (A.subtype e*t) = c • T₀ :=
    by funext i; fin_cases i <;> simp [EqualStep.shape,c]
  constructor
  · rfl
  · rw [t₀]
    change c • (b • T₀)=b • (c • T₀)
    exact smul_comm ..
  · rw [t₀]
    change (c*(p-r)) • X₀ + c • (r • X₀ + T₀) = (c*p) • X₀ + c • T₀
    module
  · rfl
  · rfl
  · rfl
  · rfl
  · intros; rfl
  · intro n hn hn'
    change rate ℝ n=_
    exact ite_eq_left ⟨hn,hn'⟩
  · intros; rfl
  · intro n hn k _
    change influence ℝ n k=_
    exact ite_eq_left hn

lemma vanishing (h : d.map A.subtype=template μ X₀ (baseEdges X₀) l b t r)
    (w : PlaceScale A a (p-r) g x e u z) (c : Family μ j₂ j₃ l a b 1 t p g) (hn : n≤9) :
    output (d.change x e u z) n=0 := by
  obtain ⟨J,P,L,N,y⟩:=c.data (A.subtype e) (fun r=>w.fixed (embedding A (r.trans (map_zero _).symm)))
  apply embedding A
  rw [map_output,map_zero]
  exact (real_data h w).zero y hn

end LineSeries
