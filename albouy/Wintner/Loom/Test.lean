module

public import Loom.Spot

@[expose] public section
noncomputable section
namespace Loom
open Set Filter Topology Polynomial

open Four Tilt Horizon
open Beam Finset Ridge Wake
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {a b c d i j : Label} {P : Label→Label→ℝ}
  {L : Grid Label}

lemma Spot.test (p : Spot m X Y L) (f : even P) (t : axial Y (flow m P X))
    (e : ¬L.Holds Z) (n : link m Y Z=0) (u : L.Holds (flow m P Z)) :
    ∃ A : Label→ℝ,∀ i j,i≠j → A i*Y j+Y i*A j=P i j := by
  have w : ∃ i,Y i≠0 := by
    by_contra! h
    exact p.base (by simp [area,h])
  apply rank_two p.mass w f
  intro V r
  obtain ⟨s,l⟩ := Gap.shift e V
  obtain ⟨a,g⟩ := p.cross_only l (by rw [link_sub,r,n,mul_zero,sub_zero])
  have B : Comb X Y (V-s • Z) a 0 := by
    intro i j
    simpa only [zero_mul,add_zero] using g i j
  obtain ⟨β,c⟩ := p.narrow f t u n
  obtain ⟨α,h⟩ := t
  refine ⟨a*α+s*β,fun i=>?_⟩
  have j := portion B m P i
  rw [flow_sub,h,c] at j
  linear_combination j

theorem derive (p : Spot m X Y L) (v : ∀ r:ℝ, ¬∀ i j,X i-X j=r*(Y i-Y j))
    (s : ∀ i j,X i=X j → Y i=Y j → i=j)
    (n : ∀ g,Tack.active X Y g → ∀ i,Y i≠0 → ∃ j,Tack.Edge X Y g i j ∧ 0<Y i*(Y i-Y j))
    (h : ∀ g i j a b, Y i=Y j → Y a=Y b → Y i≠0 →
      Tack.Edge X Y g i a → Tack.Edge X Y g j b →
      (∀ t,Tack.Edge X Y g i t → t=a) → (∀ t,Tack.Edge X Y g j t → t=b) → m a=m b)
    (e : ¬L.Holds Z) (o : link m Y Z=0)
    (C : ∀ g,Tack.active X Y g → 0<g →
      axial Y (flow m (Tack.mark X Y g) X) ∧ L.Holds (flow m (Tack.mark X Y g) Z)) :
    Tack.Frame m Y := by
  apply Tack.Diagram.frame (X:=X)
  refine ⟨p.mass,p.zeroY,p.varied,v,s,n,h,?_⟩
  intro g w r
  have d : even (Tack.mark X Y g) := by
    intro i j
    have b : Tack.Edge X Y g i j ↔ Tack.Edge X Y g j i := ⟨Tack.Edge.rev,Tack.Edge.rev⟩
    simp only [Tack.mark,b,Tack.span]
    rw [←neg_sub (X j) (X i),←neg_sub (Y j) (Y i), neg_mul_neg, neg_sq, neg_sq]
  exact p.test d (C g w r).1 e o (C g w r).2

end Loom
