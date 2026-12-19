module

public import Tilt.Mirror

/-! Which labels are exchanged, and what happens to their velocities? -/
@[expose] public section
noncomputable section
namespace Tilt
open scoped Matrix

variable {F : Type} [Field F]
  {D : Derivation ℤ F F} {M : System} {q v : Q F} {e f n A B : V F}
  {l o k X Y z : F} {i j h : Idx}

def MirrorPair (M : System) (L : V F) (q v : Q F) :=
  ∃ (i j : Idx) (b : Bool), i ≠ j ∧ M.m i = M.m j ∧ Sym L b i j q ∧ Sym L b i j v

theorem swap_same (_d : i ≠ j ∧ j ≠ h ∧ i ≠ h) (c : B i - B j = -(B j - B h)) (t : Idx) :
    B t = B (Equiv.swap i h t) := by
  have e : B i = B h := by linear_combination c
  rcases eq_or_ne t i with rfl|ti
  · rw [Equiv.swap_apply_left,e]
  rcases eq_or_ne t h with rfl|th
  · rw [Equiv.swap_apply_right,e]
  rw [Equiv.swap_apply_of_ne_of_ne ti th]

variable [Algebra ℝ F] [LinearOrder F] [IsStrictOrderedRing F]

theorem swap_opposite (d : i ≠ j ∧ j ≠ h ∧ i ≠ h) (m : M.m i = M.m h)
    (a : M.axial A = 0) (c : A i - A j = A j - A h) (t : Idx) :
    -A t = A (Equiv.swap i h t) := by
  have w : M.mass i * A i + M.mass j * A j + M.mass h * A h = 0 := by
    rw [M.axial_eq] at a
    have hd : (i=0 ∧ j=1 ∧ h=2) ∨ (i=1 ∧ j=2 ∧ h=0) ∨ (i=2 ∧ j=0 ∧ h=1) ∨
        (i=0 ∧ j=2 ∧ h=1) ∨ (i=2 ∧ j=1 ∧ h=0) ∨ (i=1 ∧ j=0 ∧ h=2) := by unfold Idx at *; omega
    rcases hd with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> linear_combination a
  have v : (M.mass h : F) = M.mass i := congrArg (algebraMap ℝ F) m.symm
  rw [v] at w
  have g : A j = 0 := by
    have hp : (0:F) < 2 * M.mass i + M.mass j :=
      add_pos (mul_pos (by norm_num) (M.mass_pos i)) (M.mass_pos j)
    apply mul_left_cancel₀ hp.ne'
    linear_combination w - M.mass i * c
  have e : -A i = A h := by linear_combination -c - 2*g
  have cv : t=i ∨ t=j ∨ t=h := by unfold Idx at *; omega
  rcases cv with rfl | rfl | rfl
  · rw [Equiv.swap_apply_left,e]
  · rw [Equiv.swap_apply_of_ne_of_ne d.1.symm d.2.1,g,neg_zero]
  · rw [Equiv.swap_apply_right,← e,neg_neg]

variable [Roots F]

theorem Shape.bodies (s : Shape D M q v e f n A B 0 l o k X Y z)
    (d : i ≠ j ∧ j ≠ h ∧ i ≠ h)
    (t : Twins (M.bond A B (lengths q Y) i j) (M.bond A B (lengths q Y) j h)) :
    MirrorPair M (M.spin q v) q v := by
  have m : M.m i = M.m h := by
    have u := t.1
    change 1 / M.m i + 1 / M.m j = 1 / M.m j + 1 / M.m h at u
    rw [add_comm (1 / M.m j)] at u
    simpa using add_right_cancel u
  have g : M.spin q v = l • e := by simpa using s.site.frame.split
  have hq (u) : q u = (X*A u) • e + (Y*B u) • f := by
    rw [s.site.frame.basis.recover s.site.inside u,s.xx,s.yy]
    rfl
  have endp (b : Bool) (hs : Sym (M.spin q v) b i h q) : MirrorPair M (M.spin q v) q v :=
    ⟨i,h,b,d.2.2,m,hs,hs.vel s.site.path.fixed s.site.path.first⟩
  rcases t.2 with ⟨a,c⟩ | ⟨a,c⟩
  · apply endp true
    intro u
    rw [g,hq,hq]
    apply move_frame s.site.frame.basis s.rates.lp.ne'
    · rw [ite_eq_left rfl,← mul_neg,swap_opposite d m s.basis.ca a]
    · rw [ite_eq_left rfl,swap_same d (B:=B) c]
  · apply endp false
    intro u
    rw [g,hq,hq]
    apply move_frame s.site.frame.basis s.rates.lp.ne'
    · simp only [Bool.false_eq_true,ite_false]
      rw [swap_same d (B:=A) a]
    · simp only [Bool.false_eq_true,ite_false]
      rw [← mul_neg,swap_opposite d m s.basis.cb c]

theorem Projected.swap (p : Projected D M q v e f n 0 l o k) :
    MirrorPair M (M.spin q v) q v := by
  obtain ⟨X,Y,A,B,z,s⟩ := p.shape
  rcases s.dynamics.right_twins s.picture with t|t|t
  · exact s.bodies (i:=0) (j:=1) (h:=2) (by decide) t
  · exact s.bodies (i:=1) (j:=2) (h:=0) (by decide) t
  · exact s.bodies (i:=2) (j:=0) (h:=1) (by decide) t

end Tilt
