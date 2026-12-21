module

public import LineFibre.Short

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

def Word (m : Col) (L : Finset PathPair) : Prop :=
  ∀ {u v I Q V₀ U B}, LineZero.Turn m I Q V₀ U B → InOrder U u v →
    2<u → u<v → Covers L Q V₀

lemma shortened (w : WidthCount c) (k : ∀ i,0<m i) (n : ¬PairedOrder m) :
    ∃ L : Finset PathPair,L.card≤3*c ∧ ∀ {u v I Q V₀ U B},
      LineZero.Turn m I Q V₀ U B → InOrder U u v → 2<u → u<v → 2≤v-u → Covers L Q V₀ := by
  by_cases j : ∃ u v l : ℝ,2<u ∧ u<v ∧ 2≤v-u ∧ Balanced (LineGuard.mass m) u v l
  · obtain ⟨u,v,l,s,r,d,e⟩:=j
    obtain ⟨L,b,f⟩:=short w k n s r d e
    refine ⟨L,b,?_⟩
    intro i j I Q V₀ U B a o h g _
    obtain ⟨_,t⟩:=a.shape n o h g
    obtain ⟨rfl,rfl,_⟩:=LineBasis.unique_shape k s r e h g t
    exact f a o
  refine ⟨∅,by simp,?_⟩
  intro u v I Q V₀ U B a o h d z
  obtain ⟨l,q⟩:=a.shape n o h d
  exact (j ⟨_,_,l,h,d,z,q⟩).elim

theorem sorted (w : WidthCount c) (k : ∀ i,0<m i) (n : ¬PairedOrder m) :
    ∃ L : Finset PathPair,L.card≤3*c ∧ Word m L := by
  by_cases j : ∃ u v l : ℝ,2<u ∧ u<v ∧ 2≤v-u ∧ Balanced (LineGuard.mass m) u v l
  · obtain ⟨u,v,l,s,r,g,e⟩:=j
    obtain ⟨L,b,f⟩:=short w k n s r g e
    refine ⟨L,b,?_⟩
    intro i j I Q V₀ U B a o h d
    obtain ⟨_,t⟩:=a.shape n o h d
    obtain ⟨rfl,rfl,_⟩:=LineBasis.unique_shape k s r e h d t
    exact f a o
  have r : ¬PairedOrder (m ∘ EqualStep.flip):=fun p=>n ⟨p.1.symm,p.2.symm⟩
  obtain ⟨L,b,f⟩:=shortened w (fun i=>k (EqualStep.flip i)) r
  refine ⟨L.image (undo EqualStep.flip),Finset.card_image_le.trans b,?_⟩
  intro u v I Q V₀ U B a o h d
  obtain ⟨_,e⟩:=a.shape n o h d
  have t : v-u≤2:=le_of_not_gt fun p=>j ⟨u,v,_,h,d,p.le,e⟩
  obtain ⟨i,q,l,p,g,y⟩:=backwards o h d
  exact restored EqualStep.flip (f (a.rename _) l p g (y t))

end

end LineFibre
