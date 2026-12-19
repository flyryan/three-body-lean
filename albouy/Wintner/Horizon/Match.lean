module

public import Horizon.Recast

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

variable {σ : Equiv.Perm Label} {e : Bool} {c r : ℝ} {n : V ℝ} {b : Row Label ℝ}

lemma alone (f : x ⬝ᵥ x=1) (e : Bool) (u : V ℝ) :
    move x e u ⬝ᵥ x=polarity e*(u ⬝ᵥ x) := by
  cases e <;> simp only [move,polarity,Bool.false_eq_true,ite_false,ite_true,mirror,
    neg_dotProduct,sub_dotProduct,smul_dotProduct,f,smul_eq_mul] <;> ring

lemma collective (f : x ⬝ᵥ y=0) (e : Bool) (u : V ℝ) :
    move x e u ⬝ᵥ y= -polarity e*(u ⬝ᵥ y) := by
  cases e <;> simp only [move,polarity,Bool.false_eq_true,ite_false,ite_true,mirror,
    neg_dotProduct,sub_dotProduct,smul_dotProduct,f,smul_eq_mul] <;> ring

lemma recast_image {w : V ℝ} (h : ∀ t,move x e t ⬝ᵥ w=c*(t ⬝ᵥ w)) (z : V ℝ)
    (σ : Equiv.Perm Label) (u : Row Label ℝ) :
    row (Four.image σ x e z u) w=recast σ c (row u w) := by
  funext j
  rw [row_entry,Four.image,Four.image,add_sub_add_left_eq_sub,←move_sub,h,recast,jump_row]

lemma linked {n : V ℝ} (f : Ortho y x n) (a : recast σ (polarity e) (row u x)=row u x)
    (b : recast σ (polarity e) (row u y)= -row u y)
    (d : recast σ (polarity e) (row u n)= -row u n) :
    Linked σ x e u := by
  intro i j
  have w {v : V ℝ} {c : ℝ} (t : ∀ s, move x e s ⬝ᵥ v=c*(s ⬝ᵥ v))
      (p : recast σ c (row u v)=row u v) :
      (u i-u j) ⬝ᵥ v=move x e (u (σ i)-u (σ j)) ⬝ᵥ v := by
    have z := recast_gap σ c (row u v) j i
    rw [p,jump_row,jump_row] at z
    exact z.trans (t _).symm
  have l := w (alone f.fn e) a
  have g := w (collective f.fe e) (by rw [recast_neg,b,neg_neg])
  have h := w (collective f.fz e) (by rw [recast_neg,d,neg_neg])
  exact (f.resolve _).trans ((by rw [l,g,h] : _ = _).trans (f.resolve _).symm)

lemma Compass.linked (t : Compass m u b x y n r k)
    (p : Pattern m (row u x) (row u y) z σ e) : Linked σ x e u := by
  obtain ⟨a,d,-⟩ := p.equal
  refine Horizon.linked t.frame a d ?_
  ext i
  simp only [t.normal,recast,jump]
  have w (j : Label) : liftV (0:V ℝ) j=0 := by cases j using Fin.cases <;> rfl
  simp [w]

end Horizon
