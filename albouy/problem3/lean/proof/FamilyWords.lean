import FamilyAxes

/-! Shorter words in the infinitesimal rotations collect all errors
made when sorting the derivative operators into a fixed order. -/
namespace Three.RealPhase.Data.Axes
noncomputable section

abbrev Word := List (Fin 3)
def act (D : Fin 3 → Phase → Phase) (w : Word) (x : Phase) := w.foldr D x

lemma join (D : Fin 3 → Phase → Phase) (u v : Word) (x : Phase) :
    act D (u++v) x=act D u (act D v x) := List.foldr_append

lemma power (D : Fin 3 → Phase → Phase) (i : Fin 3) (n : ℕ) (x : Phase) :
    act D (List.replicate n i) x=(D i)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,Function.iterate_succ_apply',←ih]
    rfl

def ordered (i j k : ℕ) : Word :=
  (List.replicate i 0++List.replicate j 1)++List.replicate k 2

lemma arrange (u : Word) : ∃ i j k, u.Perm (ordered i j k) := by
  induction u with
  | nil => exact ⟨0,0,0,List.Perm.nil⟩
  | cons a w h =>
    obtain ⟨i,j,k,y⟩ := h
    have l := y.cons a
    fin_cases a
    · exact ⟨i+1,j,k,l⟩
    · refine ⟨i,j+1,k,l.trans ?_⟩
      simp only [ordered,List.replicate_succ,List.append_assoc,List.cons_append]
      exact List.perm_middle.symm
    · refine ⟨i,j,k+1,l.trans ?_⟩
      rw [ordered,ordered,List.replicate_succ]
      exact List.perm_middle.symm

variable {D : Fin 3 → Phase → Phase} {m : Data}
  (s : ∀ i, m.Spin (unit i) (D i))
include s

lemma add (u : Word) (x y) : act D u (x+y)=act D u x+act D u y := by
  induction u with
  | nil => rfl
  | cons i u ih => exact (congrArg (D i) ih).trans ((s i).change.law.add _ _)

lemma sub (u : Word) (x y) : act D u (x-y)=act D u x-act D u y := by
  induction u with
  | nil => rfl
  | cons i u ih => exact (congrArg (D i) ih).trans ((s i).change.law.sub _ _)

lemma scalar (u : Word) (c : ℝ) (x) : act D u (sc c*x)=sc c*act D u x := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change D i (act D u (sc c*x))=sc c*D i (act D u x)
    rw [ih,prodD (s i).change.law,(s i).const,zero_mul,zero_add]

end
end Three.RealPhase.Data.Axes
