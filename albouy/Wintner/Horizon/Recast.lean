module

public import Horizon.Select

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

variable {σ : Equiv.Perm Label} {e : Bool} {c r : ℝ} {n : V ℝ} {b : Row Label ℝ}

/-- Signed relabelling on coordinates relative to body 0. -/
def recast (σ : Equiv.Perm Label) (c : ℝ) (x : V ℝ) : V ℝ :=
  fun i => c*jump x (σ 0) (σ i.succ)

lemma recast_add (σ : Equiv.Perm Label) (c : ℝ) (x y : V ℝ) :
    recast σ c (x+y)=recast σ c x+recast σ c y := by
  have a (i : Label) : liftV (x+y) i=liftV x i+liftV y i := by
    cases i using Fin.cases
    · change (0:ℝ)=0+0;ring
    · rfl
  ext i
  simp only [recast,Pi.add_apply,jump,a]
  ring

lemma recast_mul (σ : Equiv.Perm Label) (c r : ℝ) (x : V ℝ) :
    recast σ c (r • x)=r • recast σ c x := by
  ext i
  rw [recast,Pi.smul_apply,recast,jump_smul,smul_eq_mul,mul_left_comm]

lemma recast_neg (σ : Equiv.Perm Label) (c : ℝ) (x : V ℝ) :
    recast σ (-c) x= -recast σ c x := by
  ext i
  rw [recast,Pi.neg_apply,recast,neg_mul]

lemma recast_gap (σ : Equiv.Perm Label) (c : ℝ) (x : V ℝ) (i j : Label) :
    jump (recast σ c x) i j=c*jump x (σ i) (σ j) := by
  have a (l : Label) : liftV (recast σ c x) l=c*jump x (σ 0) (σ l) := by
    cases l using Fin.cases
    · change (0:ℝ)=_;rw [jump,sub_self,mul_zero]
    · rfl
  rw [jump,a,a,jump,jump,jump]
  ring

lemma recast_ok (t : c*c=1) (f : ∀ i,beam m x (σ i)=c*beam m x i) :
    recast σ c x=x := by
  funext i
  rw [recast,←beam_gap m,f,f,←mul_sub,←mul_assoc,t,one_mul,beam_gap,jump]
  change x i-0=x i
  exact sub_zero _

lemma Pattern.equal (p : Pattern m x y z σ e) :
    recast σ (polarity e) x=x ∧ recast σ (polarity e) y= -y ∧ recast σ (polarity e) z=z := by
  have a := recast_ok (by rw [neg_mul_neg,polarity_sq]) p.heights
  rw [recast_neg,neg_eq_iff_eq_neg] at a
  exact ⟨recast_ok (polarity_sq e) p.base,a,recast_ok (polarity_sq e) p.shear⟩

theorem Pattern.off_axis (p : Pattern m x y z σ e) (f : tri x y z≠0) (w : V ℝ) :
    ∃ t : ℝ, w-recast σ (polarity e) w=t • y := by
  obtain ⟨s,d,k⟩ := p.equal
  have j := cram x y z w
  have a := congrArg (recast σ (polarity e)) j
  rw [recast_mul,recast_add,recast_add,recast_mul,recast_mul,recast_mul,s,d,k,smul_neg] at a
  refine ⟨(tri x y z)⁻¹*(2*tri x w z),?_⟩
  apply smul_right_injective _ f
  dsimp only
  rw [smul_sub,j,a,smul_smul,mul_inv_cancel_left₀ f,mul_smul,two_smul]
  abel

end Horizon
