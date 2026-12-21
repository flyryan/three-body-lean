module

public import LineNormal.Rename

@[expose] public section
noncomputable section
namespace LineNormal
open scoped Matrix Classical
open Four Tilt Horizon Strait Set Filter Topology Beam
open LineGuard EqualStep
variable {m : Label → ℝ} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : V ℝ} {α β γ u v ν σ p δ t : ℝ}


open LineCensus

lemma backwards (o : InOrder U u v) (h : 2<u) (d : u<v) :
    ∃ a b, InOrder (U ∘ EqualStep.flip) a b ∧ 2<a ∧ a<b ∧ (v-u≤2 → 2≤b-a) := by
  have n:=sub_pos.mpr d
  let a:=2*(v-2)/(v-u)
  let b:=2*v/(v-u)
  have r (i : Label) : (U ∘ EqualStep.flip) i - (U ∘ EqualStep.flip) 0 =
      (sites u v (EqualStep.flip i)/2 - v/2) • (U 1-U 0) := by
    change U (EqualStep.flip i)-U 3=_
    rw [←sub_sub_sub_cancel_right _ _ (U 0),o (EqualStep.flip i),o 3,←sub_smul]
    rfl
  refine ⟨a,b,?_,(lt_div_iff₀ n).mpr (by linarith),
    (div_lt_div_iff_of_pos_right n).mpr (by linarith),?_⟩
  · intro i
    rw [r,r,smul_smul]
    congr 1
    fin_cases i <;> norm_num [EqualStep.flip,LineGuard.sites,Fin.rev,a,b] <;>
      field_simp <;> ring
  · intro k
    unfold a b
    rw [←sub_div,le_div_iff₀ n]
    linarith

def Word (m : Label→ℝ) (L : Finset PathPair) : Prop :=
  ∀ {u v I Q V₀ U B}, Turn m I Q V₀ U B → InOrder U u v → 2<u → u<v → Covers L Q V₀

/-- Choose the shorter outer gap once per mass order, even if a flight
is not known to exist. -/
theorem eight (k : ∀ i,0<m i) (n : ¬PairedOrder m) :
    ∃ L : Finset PathPair,L.card≤8 ∧ Word m L := by
  by_cases w : ∃ u v l : ℝ,2<u ∧ u<v ∧ 2≤v-u ∧ Balanced (LineGuard.mass m) u v l
  · obtain ⟨u,v,l,s,r,g,e⟩:=w
    obtain ⟨L,c,f⟩:=ordered k n
    refine ⟨L,c,?_⟩
    intro i j I Q V₀ U B a o h d
    obtain ⟨_,t⟩:=a.shape n o h d
    obtain ⟨rfl,rfl,_⟩:=LineBasis.unique_shape k s r e h d t
    exact f a o h d g
  have r : ¬PairedOrder (m ∘ EqualStep.flip):=fun p=>n ⟨p.1.symm,p.2.symm⟩
  obtain ⟨L,c,f⟩:=ordered (fun i=>k (EqualStep.flip i)) r
  refine ⟨L.image (undo EqualStep.flip),Finset.card_image_le.trans c,?_⟩
  intro u v I Q V₀ U B a o h d
  obtain ⟨_,e⟩:=a.shape n o h d
  have t : v-u≤2:=le_of_not_gt fun p=>w ⟨u,v,_,h,d,p.le,e⟩
  obtain ⟨i,j,l,p,q,y⟩:=backwards o h d
  exact restored EqualStep.flip (f (a.rename _) l p q (y t))

end LineNormal
