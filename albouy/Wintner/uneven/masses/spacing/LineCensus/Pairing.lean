module

public import MassCount.Bounds
public import LineControl.Realize
public import Compass.Nine

@[expose] public section
noncomputable section
namespace LineCensus
open Four Tilt Horizon Compass Set Filter Topology
open scoped Matrix Classical

variable {m : Label → ℝ} {u : Row Label ℝ}

/-- Two equal pairs, with the labels free. All equal counts too. -/
def Paired (m : Label → ℝ) : Prop :=
  (m 0=m 1 ∧ m 2=m 3) ∨ (m 0=m 2 ∧ m 1=m 3) ∨ (m 0=m 3 ∧ m 1=m 2)

theorem chord (a : Apart u) (l : Beam.Straight u) {i j k h : Label}
    (w : i≠j) (b : edge u i k=edge u j k) (c : edge u i h=edge u j h) : k=h := by
  obtain ⟨x,y,z,r,f⟩:=l.choose
  have m (p q : Label) : edge u p q=(Beam.angle u x p-Beam.angle u x q)^2 := by
    rw [edge,r p q,smul_dotProduct,dotProduct_smul,f.en,smul_eq_mul,smul_eq_mul]
    ring
  rw [m,m] at b c
  apply r.inject a
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show
    (Beam.angle u x i-Beam.angle u x j)*(Beam.angle u x k-Beam.angle u x h)=0 by
      linear_combination (c-b)/2)).resolve_left
  exact sub_ne_zero.mpr ((r.inject a).ne w)

theorem two_pairs (a : Apart u) (l : Beam.Straight u) (p : Pass m u) : Paired m := by
  obtain ⟨_,σ,⟨i,r⟩,v,e,d⟩:=p
  have s : (σ : Label→Label)∈Compass.nine :=
    (Compass.nine_iff _).mpr ⟨v,i,fun h=>r (congrArg u h)⟩
  have w {f : Label→Label} (g : (σ : Label→Label)=f) :
      (∀ j, m j=m (f j)) ∧ (∀ j k,f j=j → f k=k → j=k) := by
    subst f
    refine ⟨fun j=>(e j).symm,?_⟩
    intro j k b c
    apply chord a l (show σ i≠i from fun t=>r (congrArg u t))
    · simpa only [b] using d i j
    · simpa only [c] using d i k
  simp only [Compass.nine,List.mem_cons,List.not_mem_nil,or_false] at s
  rcases s with q|q|q|q|q|q|q|q|q
  · exact absurd ((w q).2 2 3 rfl rfl) (by decide)
  · exact absurd ((w q).2 1 3 rfl rfl) (by decide)
  · exact absurd ((w q).2 1 2 rfl rfl) (by decide)
  · exact absurd ((w q).2 0 3 rfl rfl) (by decide)
  · exact absurd ((w q).2 0 2 rfl rfl) (by decide)
  · exact absurd ((w q).2 0 1 rfl rfl) (by decide)
  · exact .inl ⟨(w q).1 0,(w q).1 2⟩
  · exact .inr (.inl ⟨(w q).1 0,(w q).1 1⟩)
  · exact .inr (.inr ⟨(w q).1 0,(w q).1 1⟩)

end LineCensus
