module

public import Tack.Max

@[expose] public section
noncomputable section
namespace Tack
open Set Filter Topology Polynomial

open Four Horizon
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {a b c d i j : Label} {g h : ℝ}

lemma together (D : Diagram m X Y) (e : a≠b) (u : Y a=Y b)
    (f : Edge X Y g i a) (w : Edge X Y g i b) :
    X a-X i= -(X b-X i) := by
  have t := f.rev.scale
  rw [u, ←w.rev.scale] at t
  rcases abs_eq_abs.mp t with r|r
  · exact (e (D.separate a b (sub_left_inj.mp r) u)).elim
  exact r

lemma singleton (D : Diagram m X Y) (p : Top X Y g) (z : ∀ j,Y j≠0)
    (l : All a b c d) (e : Y a=Y b) (v : Y b=Y c) : False := by
  have one (u i j : Label) (s : All u i j d) (A : Y u=Y i) (B : Y u=Y j) :
      Edge X Y g d u := by
    obtain ⟨w,f,_⟩ := D.descend g p.acts _ (z u)
    rcases s.cases w with h|h|h|h <;> subst w
    · exact (f.1 rfl).elim
    · exact (f.1 A).elim
    · exact (f.1 B).elim
    exact f.rev
  have r := one _ _ _ l e (e.trans v)
  have f := one _ _ _ l.first e.symm v
  have u := one _ _ _ l.mid.first (e.trans v).symm v.symm
  apply l.jk
  exact D.separate _ _ (by linarith [together D l.ij e r f,together D l.ik (e.trans v) r u]) v

lemma Top.cap (p : Top X Y g) (e : Y a≠Y b) :
    |X a-X b|≤ g*|Y a-Y b| :=
  (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr e))).mp (p.bound a b)

lemma apart (D : Diagram m X Y) (p : Top X Y g) (l : All a b c d)
    (v : Y a=Y b) (t : Y c=Y d)
    (e : Edge X Y g a c) (f : Edge X Y g a d) : False := by
  have h := together D l.kl t e f
  have j := p.cap (show Y c≠Y b from by rw [←v];exact e.1.symm)
  have k := p.cap (show Y d≠Y b from by rw [←v];exact f.1.symm)
  rw [←v,←e.rev.scale] at j
  rw [←v,←f.rev.scale] at k
  have u : X a=X b := by
    rw [h,abs_neg] at j
    rcases le_total (X a) (X d) with w|w
    · rw [abs_of_nonneg (sub_nonneg.mpr w),abs_le] at j k
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr w),abs_le] at j k
    linarith
  exact l.ij (D.separate _ _ u v)

end Tack
