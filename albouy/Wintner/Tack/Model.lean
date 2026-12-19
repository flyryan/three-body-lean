module

public import Horizon.Labels

@[expose] public section
noncomputable section
namespace Tack
open Set Filter Topology Polynomial

open Four Horizon
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {a b c d i j : Label} {g h : ℝ}

/-- Size of the slope measured relative to the height axis. -/
def size (X Y : Label → ℝ) (i j : Label) := |X i-X j|/|Y i-Y j|
def Edge (X Y : Label → ℝ) (g : ℝ) (i j : Label) :=
  Y i ≠ Y j ∧ size X Y i j=g

lemma size_symm (X Y : Label→ℝ) (i j : Label) : size X Y i j=size X Y j i := by
  unfold size
  rw [abs_sub_comm, abs_sub_comm (Y i)]

lemma Edge.rev (e : Edge X Y g i j) : Edge X Y g j i :=
  ⟨e.1.symm, (size_symm X Y _ _).trans e.2⟩

lemma Edge.scale (e : Edge X Y g i j) : |X i-X j|=g*|Y i-Y j| :=
  (div_eq_iff (abs_ne_zero.mpr (sub_ne_zero.mpr e.1))).mp e.2

lemma Edge.ne (e : Edge X Y g i j) (t : 0<g) : X i≠X j := by
  intro r
  have h := e.scale
  rw [r,sub_self,abs_zero] at h
  exact (mul_pos t (abs_pos.mpr (sub_ne_zero.mpr e.1))).ne h

def span (X Y : Label → ℝ) (i j : Label) := Real.sqrt ((X j-X i)^2+(Y j-Y i)^2)

def mark (X Y : Label → ℝ) (g : ℝ) (i j : Label) :=
  if Edge X Y g i j then (X j-X i)*(Y j-Y i)/span X Y i j ^ 5 else 0

lemma Edge.span_pos (e : Edge X Y g i j) : 0<span X Y i j :=
  Real.sqrt_pos_of_pos
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr e.1.symm)))

lemma Edge.mark_ne (e : Edge X Y g i j) (t : 0<g) : mark X Y g i j≠0 := by
  rw [mark, ite_eq_left e]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (e.ne t).symm) (sub_ne_zero.mpr e.1.symm))
    (pow_ne_zero _ e.span_pos.ne')

def active (X Y : Label → ℝ) (g : ℝ) := ∃ i j, Edge X Y g i j

structure Diagram (m X Y : Label → ℝ) : Prop where
  mass : ∀ i,0<m i
  mean : ∑ i,m i*Y i=0
  varied : ∃ i j,Y i≠Y j
  wide : ∀ w : ℝ, ¬∀ i j,X i-X j=w*(Y i-Y j)
  separate : ∀ i j,X i=X j → Y i=Y j → i=j
  descend : ∀ g,active X Y g → ∀ i,Y i≠0 → ∃ j,Edge X Y g i j ∧ 0<Y i*(Y i-Y j)
  fair : ∀ g i j a b, Y i=Y j → Y a=Y b → Y i≠0 →
    Edge X Y g i a → Edge X Y g j b →
    (∀ s,Edge X Y g i s → s=a) → (∀ s,Edge X Y g j s → s=b) → m a=m b
  pair : ∀ g,active X Y g → 0<g → ∃ A : Label → ℝ,
    ∀ i j,i≠j → A i*Y j+Y i*A j=mark X Y g i j

/-- The involution acts by a scalar on the whole centered complement of Y. -/
def Frame (m Y : Label → ℝ) :=
  ∃ (σ : Equiv.Perm Label) (e : Bool), Choice σ e ∧ (∀ i,m (σ i)=m i) ∧
    (∀ i,Y (σ i)= -polarity e*Y i) ∧
    ∀ Z : Label→ℝ,(∑ i,m i*Z i)=0 → (∑ i,m i*Y i*Z i)=0 →
      ∀ i,Z (σ i)=polarity e*Z i

end Tack
