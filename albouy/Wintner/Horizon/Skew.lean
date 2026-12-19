module

public import Horizon.ReflectPair

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

variable {σ : Equiv.Perm Label} {e : Bool} {c r : ℝ} {n : V ℝ} {b : Row Label ℝ}
variable {I : Set ℝ} {q v : ℝ → Row Label ℝ}

lemma Choice.twice (d : Choice σ e) : ∀ i,σ (σ i)=i := by
  obtain ⟨i,j,l,o,a,b|b⟩ := d
  · rw [b.1]
    exact fun u => Equiv.swap_apply_self _ _ _
  rw [b.1]
  obtain ⟨f,g,h,w⟩ := a.mid.values
  intro p
  rcases a.cases p with t|t|t|t <;> rw [t] <;> simp only [f,g,h,w]

lemma Choice.recast_twice (d : Choice σ e) (x : V ℝ) :
    recast σ (polarity e) (recast σ (polarity e) x)=x := by
  funext i
  rw [recast,recast_gap,d.twice,d.twice,←mul_assoc,polarity_sq,one_mul,jump]
  exact sub_zero _

lemma Choice.lock (d : Choice σ e) (a : recast σ (polarity e) y= -y)
    (w : x-recast σ (-polarity e) x=r • y) :
    x-recast σ (-polarity e) x=0 := by
  rw [recast_neg,sub_neg_eq_add] at w ⊢
  have z := congrArg (recast σ (polarity e)) w
  rw [recast_add,d.recast_twice,add_comm,w,recast_mul,a,smul_neg] at z
  rw [w]
  ext i
  have t := congrFun z i
  rw [Pi.neg_apply] at t
  change _ = 0
  linarith

namespace Arrangement
variable (w : Arrangement m u b x y n r k σ e)
include w

lemma along_y : row (alter σ x e b) y=recast σ (-polarity e) (row b y) :=
  recast_image (collective w.frame.fe e) _ _ _

lemma along_n : row (alter σ x e b) n=row b n := by
  rw [alter,recast_image (collective w.frame.fz e),w.offset,recast_mul,recast_neg,
    w.pattern.equal.2.1,neg_neg]

lemma vertical : ∀ i,alter σ x e b i ⬝ᵥ n=b i ⬝ᵥ n := by
  have q : alter σ x e b 0=b 0 := by rw [alter,Four.image,shift,sub_add_cancel]
  intro i
  cases i using Fin.cases with
  | zero => rw [q]
  | succ j =>
    have t := congrFun w.along_n j
    rw [row_entry',row_entry',q] at t
    exact sub_left_inj.mp t

lemma crossed : ∃ c : ℝ,row b x-row (alter σ x e b) x=c • row u y := by
  rw [alter,recast_image (alone w.frame.fn e)]
  apply w.pattern.off_axis
  rw [tri_sub₃,tri_mul₃,diag2,mul_zero,sub_zero]
  exact w.independent
end Arrangement

end Horizon
