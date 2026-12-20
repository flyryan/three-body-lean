module

public import LineBalance.Two
public import LineCensus.Grid

@[expose] public section
noncomputable section
namespace LineBalance
open Four LineCensus Set
open scoped Matrix Classical

variable {X m n : Label→ℝ} {κ ρ a b c t : ℝ}

lemma draw_shift (m X : Label→ℝ) (x : ℝ) (i : Label) :
    draw m (fun i=>X i+x) i=draw m X i := by
  simp only [draw,add_sub_add_right_eq_sub]

lemma translate (h : Steady m X κ) (x : ℝ) : Steady m (fun i=>X i+x) κ := by
  intro i j
  have s:=h i j
  unfold defect at s ⊢
  rw [draw_shift,draw_shift]
  linarith

lemma normalize (s : Steady m X κ)
    (h : X 1-X 0=a) (k : X 2-X 1=b) (r : X 3-X 2=c) :
    Steady m (row a b c) κ := by
  have f : row a b c=(fun i=>X i+(-X 0)) := by
    funext i
    fin_cases i <;> simp [row] <;> linarith
  rw [f]
  exact translate s _

def Central (m : Label→ℝ) (a b c : ℝ) := ∃ κ, Steady m (row a b c) κ

lemma forced (p : ∀ i,0<m i) (g : OptionAt m a b c) :
    (PairedOrder m ∧ a=c) ∨ Central m a b c := by
  rcases g.split p with f|⟨_,_,_,_,k,h,s,l⟩
  · exact .inl f
  exact .inr ⟨_,normalize k h s l⟩

lemma Central.pin {i j : Label} (p : ∀ i,0<m i) (q : ∀ i,0<n i)
    (s : 0<a) (t : 0<b) (l : 0<c)
    (h : Central m a b c) (k : Central n a b c)
    (e : EIndex i) (o : OIndex j) (x : m i=n i) (y : m j=n j) :
    m=n := by
  obtain ⟨_,f⟩:=h
  obtain ⟨_,g⟩:=k
  exact (LineBalance.pin p q (increasing s t l) f g e o x y).2

theorem left_two (p : ∀ i,0<m i) (q : ∀ i,0<n i)
    (g : OptionAt m a b c) (f : OptionAt n a b c)
    (z : a≠c) (r : m 0=n 0) (s : m 1=n 1) : m=n := by
  obtain ⟨k,l,u⟩:=g.positive
  exact Central.pin p q k l u ((forced p g).resolve_left fun w=>z w.2)
    ((forced q f).resolve_left fun w=>z w.2) (.inl rfl) (.inl rfl) r s

end LineBalance
