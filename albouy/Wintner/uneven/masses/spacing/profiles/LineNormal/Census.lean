module

public import LineNormal.Reverse

@[expose] public section
noncomputable section
namespace LineNormal
open scoped Matrix Classical
open Four Tilt Horizon Strait Set Filter Topology Beam
open LineGuard EqualStep
variable {m : Label → ℝ} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : V ℝ} {α β γ u v ν σ p δ t : ℝ}


open LineCensus

lemma word_sort (a : Turn m I Q V₀ U B) :
    ∃ π ∈ orders,∃ u v,InOrder (U ∘ π) u v ∧ 2<u ∧ u<v := by
  obtain ⟨_,⟨_,x,_,_,_,_,e⟩,_⟩:=a.shear
  have k : Straight U := ⟨x,fun g=>by
    have n:=e.orthogonal.en;rw [g,zero_dotProduct] at n; exact zero_ne_one n,
    fun i j=>⟨_,e.line i j⟩⟩
  obtain ⟨π,u,v,h,d,o⟩:=LinePack.straighten a.away k
  by_cases p : LineCensus.forward π
  · exact ⟨π,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,u,v,o,h,d⟩
  obtain ⟨u',v',r,b,c,_⟩:=backwards o h d
  exact ⟨rev π,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(rev_iff π).mpr p⟩,u',v',r,b,c⟩

theorem collect (k : ∀ i,0<m i) (n : ¬Paired m) :
    ∃ L : Finset PathPair,L.card≤96 ∧ ∀ {I Q V₀ U B},
      Turn m I Q V₀ U B → Covers L Q V₀ := by
  have each (π : Order) : ∃ L : Finset PathPair,L.card≤8 ∧ Word (m ∘ π) L :=
    eight (fun i=>k (π i)) (fun d=>n (LinePencil.pairs π d))
  choose L c r using each
  let T (π : Order):=(L π).image (undo π)
  refine ⟨orders.biUnion T,?_,?_⟩
  · calc
      _ ≤ ∑ π∈orders,(T π).card := Finset.card_biUnion_le
      _ ≤ ∑ _π∈orders,8 := Finset.sum_le_sum (fun π _=>Finset.card_image_le.trans (c π))
      _ = 96 := by simp [twelve]
  intro I Q V₀ U B a
  obtain ⟨π,j,u,v,o,h,d⟩:=word_sort a
  obtain ⟨w,b,e⟩:=restored π (r π (a.rename π) o h d)
  exact ⟨w,Finset.mem_biUnion.mpr ⟨π,j,b⟩,e⟩

end LineNormal
