module

public import LineZero.Rename

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}
open EqualStep Tilt Horizon Set Filter Topology LinePencil
variable {I : Set ℝ} {Q V₀ : ℝ→Four.Row Label ℝ} {U B : Four.Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ ν σ p δ : ℝ}

open LineCensus

def Word (m : Label→ℝ) (L : Finset Picture) : Prop :=
  ∀ {u v I Q V₀ U B}, Turn m I Q V₀ U B → InOrder U u v → 2<u → u<v → Covers L U B

/-- Choose the shorter outer gap once per mass order, even if a flight
is not known to exist. -/
theorem per_order (k : ∀ i,0<m i) (n : ¬PairedOrder m) :
    ∃ L : Finset Picture,L.card≤3 ∧ Word m L := by
  by_cases w : ∃ u v l : ℝ,2<u ∧ u<v ∧ 2≤v-u ∧ Balanced (LineGuard.mass m) u v l
  · obtain ⟨u,v,l,s,r,g,e⟩:=w
    obtain ⟨L,c,f⟩:=short k n
    refine ⟨L,c,?_⟩
    intro i j I Q V₀ U B a o h d
    obtain ⟨_,t⟩:=a.shape n o h d
    obtain ⟨rfl,rfl,_⟩:=LineBasis.unique_shape k s r e h d t
    exact f a o h d g
  have r : ¬PairedOrder (m ∘ EqualStep.flip):=fun p=>n ⟨p.1.symm,p.2.symm⟩
  obtain ⟨L,c,f⟩:=short (fun i=>k (EqualStep.flip i)) r
  refine ⟨L.image (undo EqualStep.flip),Finset.card_image_le.trans c,?_⟩
  intro u v I Q V₀ U B a o h d
  obtain ⟨_,e⟩:=a.shape n o h d
  have t : v-u≤2:=le_of_not_gt fun p=>w ⟨u,v,_,h,d,p.le,e⟩
  obtain ⟨i,j,l,p,q,y⟩:=LineNormal.backwards o h d
  exact restored EqualStep.flip (f (a.rename _) l p q (y t))

lemma word_sort (a : Turn m I Q V₀ U B) :
    ∃ π ∈ orders,∃ u v,InOrder (U ∘ π) u v ∧ 2<u ∧ u<v := by
  obtain ⟨_,x,_,_,_,_,e⟩:=a.shear
  have k : Straight U := ⟨x,fun g=>by
    have n:=e.orthogonal.en;rw [g,zero_dotProduct] at n; exact zero_ne_one n,
    fun i j=>⟨_,e.line i j⟩⟩
  obtain ⟨π,u,v,h,d,o⟩:=LinePack.straighten a.away k
  by_cases p : LineCensus.forward π
  · exact ⟨π,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,u,v,o,h,d⟩
  obtain ⟨u',v',r,b,c,_⟩:=LineNormal.backwards o h d
  exact ⟨rev π,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(rev_iff π).mpr p⟩,u',v',r,b,c⟩

theorem collect (k : ∀ i,0<m i) (n : ¬Paired m) :
    ∃ L : Finset Picture,L.card≤36 ∧ ∀ {I Q V₀ U B},
      Turn m I Q V₀ U B → Covers L U B := by
  have each (π : Order) : ∃ L : Finset Picture,L.card≤3 ∧ Word (m ∘ π) L :=
    per_order (fun i=>k (π i)) (fun d=>n (LinePencil.pairs π d))
  choose L c r using each
  let T (π : Order):=(L π).image (undo π)
  refine ⟨orders.biUnion T,?_,?_⟩
  · calc
      _ ≤ ∑ π∈orders,(T π).card := Finset.card_biUnion_le
      _ ≤ ∑ _π∈orders,3 := Finset.sum_le_sum (fun π _=>Finset.card_image_le.trans (c π))
      _ = 36 := by simp [twelve]
  intro I Q V₀ U B a
  obtain ⟨π,j,u,v,o,h,d⟩:=word_sort a
  obtain ⟨w,b,e⟩:=restored π (r π (a.rename π) o h d)
  exact ⟨w,Finset.mem_biUnion.mpr ⟨π,j,b⟩,e⟩


end LineZero
