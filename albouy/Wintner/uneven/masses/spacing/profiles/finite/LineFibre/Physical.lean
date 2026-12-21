module

public import LineFibre.Collect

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
variable {G : ℝ} {c : ℕ}

def FiniteList (m : Col) (c : ℕ) : Prop :=
  ∃ L : Finset PathPair,L.card≤c ∧ ∀ {I Q V₀ U},
    Separate m I Q V₀ U → (∀ᶠ t in atTop,leanOn (Q t)) → Straight U →
      ¬Plane I Q → Covers L Q V₀

theorem bounded (w : WidthCount c) (g : 0<G) (k : ∀ i,0<m i) (n : ¬Paired m) :
    FiniteList (fun i=>G*m i) (36*c+96) := by
  obtain ⟨Z,H,b,j,f⟩:=counts w g k n
  refine ⟨Z∪H,(Finset.card_union_le ..).trans (Nat.add_le_add b j),?_⟩
  intro I Q V₀ U s l r np
  obtain ⟨_,_,e⟩:=(f s l r).resolve_left np
  rcases e with ⟨_,x,h,y⟩|⟨_,x,h,y⟩
  · exact ⟨x,Finset.mem_union_left _ h,y⟩
  exact ⟨x,Finset.mem_union_right _ h,y⟩

/-- The exceptional central collinear case, with no partition into two equal-mass pairs.
All scales, offsets and velocity directions are free. The finite list covers
whole motion tails, modulo one common change of coordinates and clock. -/
theorem unpaired (g : 0<G) (k : ∀ i,0<m i) (n : ¬Paired m) :
    FiniteList (fun i=>G*m i) 672 :=
  bounded sixteen g k n

theorem zero_shear (g : 0<G) (k : ∀ i,0<m i) (n : ¬Paired m) :
    ∃ L : Finset PathPair,L.card≤576 ∧ ∀ {I Q V₀ U B},
      Separate (fun i=>G*m i) I Q V₀ U →
      (∀ᶠ t in atTop,leanOn (Q t)) → ¬Plane I Q →
      Gives (fun i=>G*m i) Q U B → Slope U B 0 → Covers L Q V₀ := by
  obtain ⟨L,c,f⟩:=collect sixteen (fun i=>mul_pos g (k i)) (effective g n)
  exact ⟨L,c,fun s l np b r=>f ⟨s,b,l,np,r⟩⟩

#print axioms counts
#print axioms unpaired
#print axioms zero_shear

end

end LineFibre
