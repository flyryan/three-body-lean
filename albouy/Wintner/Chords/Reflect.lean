module

public import Chords.Opposite
public import Four.Images

/-! Taking Newtonian accelerations preserves the central pairing. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


variable {X : Row ι ℝ} {r : ℝ} {σ : Equiv.Perm ι}

theorem Opposite.sum (k : Opposite m x y r σ) (p : Model X a b c x y) :
    ∃ z : V ℝ, ∀ i, X (σ i)+X i=z := by
  refine ⟨X b+X b+r • (X a-X b)+r • (X c-X b),fun i => ?_⟩
  calc
    _ = X b+X b+(X (σ i)-X b)+(X i-X b) := by abel
    _ = X b+X b+(x (σ i)+x i) • (X a-X b)+(y (σ i)+y i) • (X c-X b) := by
      rw [p (σ i),p i]; module
    _ = _ := by rw [k.first,k.second]

theorem Opposite.forces [Fintype ι] (k : Opposite m x y r σ) (p : Model X a b c x y) :
    ∀ i,force m X (σ i) = -force m X i := by
  obtain ⟨z,hz⟩ := k.sum p
  have eq : Four.image σ 0 false z X = X := by
    funext i
    simp only [Four.image,move,mirror,Bool.false_eq_true,ite_false,smul_zero,sub_zero]
    rw [←hz i];abel
  intro i
  have g := image_force k.weight 0 z false X i
  rw [eq] at g
  simp only [move,mirror,Bool.false_eq_true,ite_false,smul_zero,sub_zero] at g
  exact neg_eq_iff_eq_neg.mp g.symm

theorem Design.normalized (h : Design m x y a b c) :
    x a=1 ∧ y a=0 ∧ x b=0 ∧ y b=0 ∧ x c=0 ∧ y c=1 := by
  rcases h.form with ⟨d,p⟩|⟨d,e,f,o,p⟩ <;> exact ⟨p.ax,p.ay,p.bx,p.by0,p.cx,p.cy⟩

theorem Design.symmetry (h : Design m x y a b c) :
    ∃ σ : Equiv.Perm ι, σ b≠b ∧ Function.Involutive σ ∧
      (∀ i,m (σ i)=m i) ∧ ∀ X : Row ι ℝ, Model X a b c x y →
        ∃ z : V ℝ, ∀ i,X (σ i)+X i=z := by
  obtain ⟨r,hr,σ,g⟩ : ∃ r:ℝ,r ≠ 0 ∧ ∃ σ,Opposite m x y r σ := by
    rcases h.form with ⟨d,p⟩|⟨d,e,f,o,p⟩
    · exact ⟨1,one_ne_zero,p.opposite h.unique⟩
    · exact ⟨2,by norm_num,p.opposite h.unique⟩
  refine ⟨σ,?_,?_,g.weight,fun _ e => g.sum e⟩
  · intro t
    have v := g.first b
    rw [t,h.normalized.2.2.1,add_zero] at v
    exact hr v.symm
  intro i
  apply g.apply h.unique <;> rw [add_comm]
  · exact g.first i
  · exact g.second i

end Chords
