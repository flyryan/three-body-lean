module

public import LineFibre.Order

@[expose] public section
namespace LineFibre
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts EqualStep
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


open Tilt Horizon Set Filter Topology Strait
variable {m : Col} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ u v ν σ p δ t l ω : ℝ}

open LineNormal LineCensus
variable {c : ℕ}

theorem collect (w : WidthCount c) (k : ∀ i,0<m i) (n : ¬Paired m) :
    ∃ L : Finset PathPair,L.card≤36*c ∧ ∀ {I Q V₀ U B},
      LineZero.Turn m I Q V₀ U B → Covers L Q V₀ := by
  have each (π : Order) : ∃ L : Finset PathPair,L.card≤3*c ∧ Word (m ∘ π) L :=
    sorted w (fun i=>k (π i)) (fun d=>n (LinePencil.pairs π d))
  choose L j r using each
  let T (π : Order):=(L π).image (undo π)
  refine ⟨orders.biUnion T,?_,?_⟩
  · calc
      _ ≤ ∑ π∈orders,(T π).card := Finset.card_biUnion_le
      _ ≤ ∑ _π∈orders,3*c := Finset.sum_le_sum (fun π _=>Finset.card_image_le.trans (j π))
      _ = 36*c := by simp [twelve,←mul_assoc]
  intro I Q V₀ U B a
  obtain ⟨π,i,u,v,o,h,d⟩:=LineZero.word_sort a
  obtain ⟨x,b,e⟩:=restored π (r π (a.rename π) o h d)
  exact ⟨x,Finset.mem_biUnion.mpr ⟨π,i,b⟩,e⟩

variable {G : ℝ}

/-- From the four-body equations and a separated collinear exit,
with effective masses G*m. The two lists cover late motions with both
positions and velocities, up to the same transformations on the whole tail. -/
theorem counts (w : WidthCount c) (g : 0<G) (k : ∀ i,0<m i) (n : ¬Paired m) :
    ∃ Z H : Finset PathPair, Z.card≤36*c ∧ H.card≤96 ∧
      ∀ {I Q V₀ U}, Separate (fun i=>G*m i) I Q V₀ U →
        (∀ᶠ t in atTop,leanOn (Q t)) → Straight U →
        Plane I Q ∨ ∃ B,Gives (fun i=>G*m i) Q U B ∧
          ((Slope U B 0 ∧ Covers Z Q V₀) ∨
            (∃ β,Slope U B β ∧ 4*β^2=1) ∧ Covers H Q V₀) := by
  obtain ⟨Z,b,z⟩:=collect w (fun i=>mul_pos g (k i)) (effective g n)
  obtain ⟨H,d,h⟩:=LineNormal.alternatives g k n
  refine ⟨Z,H,b,d,?_⟩
  intro I Q V₀ U s l r
  apply or_iff_not_imp_left.mpr
  intro np
  obtain ⟨B,o,e⟩:=(h s l r).resolve_left np
  exact ⟨B,o,e.imp_left (fun a=>⟨a,z ⟨s,o,l,np,a⟩⟩)⟩

end

end LineFibre
