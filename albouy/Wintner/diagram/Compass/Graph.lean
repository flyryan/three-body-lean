module

public import Compass.Metric

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
/-- The six squared lengths and four mass labels admit an order-two
symmetry. At least one *velocity* must change under relabeling. -/
def Pass (m : Label → ℝ) (u : Row Label ℝ) : Prop :=
  Flat u ∧ ∃ σ : Equiv.Perm Label, (∃ i, u (σ i)≠u i) ∧
    Function.Involutive σ ∧ (∀ i,m (σ i)=m i) ∧
    ∀ i j,edge u (σ i) (σ j)=edge u i j

lemma perm_cases (a : All i j k l) (s : σ i=j) (v : Function.Involutive σ) :
    σ=Equiv.swap i j ∨ σ=opposite i k j l := by
  have t : σ j=i := s ▸ v i
  have g : ∀ r, r≠i → r≠j → σ r=k ∨ σ r=l := by
    intro r ri rj
    rcases a.cases (σ r) with h|h|h|h
    · exact (rj (σ.injective (h.trans t.symm))).elim
    · exact (ri (σ.injective (h.trans s.symm))).elim
    · exact .inl h
    · exact .inr h
  rcases g k a.ik.symm a.jk.symm with h|h
  · have w : σ l=l := (g l a.il.symm a.jl.symm).resolve_left
      (fun w=>a.kl (σ.injective (h.trans w.symm)))
    left
    apply Equiv.ext
    intro r
    rcases a.cases r with z|z|z|z <;> rw [z] <;>
      simp only [s,t,h,w,Equiv.swap_apply_left,Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne a.ik.symm a.jk.symm,
        Equiv.swap_apply_of_ne_of_ne a.il.symm a.jl.symm]
  · have w : σ l=k := h ▸ v k
    right
    obtain ⟨x,y,z,r⟩:=a.mid.values
    apply Equiv.ext
    intro f
    rcases a.cases f with p|p|p|p <;> rw [p] <;> simp only [s,t,h,w,x,y,z,r]

theorem plan (g : Pass m u) (d : Four.Apart u) :
    ∃ σ : Equiv.Perm Label, (∃ i, σ i≠i) ∧ Function.Involutive σ ∧
      (∀ i, m (σ i)=m i) ∧ Design σ u := by
  obtain ⟨f,σ,⟨i,ni⟩,e,hm,h⟩:=g
  have pi : i≠σ i := fun b=>ni (congrArg u b.symm)
  refine ⟨σ,⟨i,pi.symm⟩,e,hm,?_⟩
  generalize w : σ i=j at pi
  obtain ⟨k,l,a⟩:=All.extend pi
  have p := sub_ne_zero.mpr (d _ _ a.ij)
  have c := h i k
  have b := h i l
  rcases perm_cases a w e with z|z
  · rw [z]
    rw [w,z,Equiv.swap_apply_of_ne_of_ne a.ik.symm a.jk.symm] at c
    rw [w,z,Equiv.swap_apply_of_ne_of_ne a.il.symm a.jl.symm] at b
    exact symmetry_one f a p (sub_ne_zero.mpr (d _ _ a.kl)) c.symm b.symm
  · rw [z]
    rw [w,z,a.mid.values.2.1] at c
    rw [w,z,a.mid.values.2.2.2] at b
    exact symmetry_two f a p c.symm b.symm

end Compass
