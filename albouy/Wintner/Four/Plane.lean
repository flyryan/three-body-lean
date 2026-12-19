module

public import Four.Images

/-! A body plane with no transverse relative velocity at one regular
configuration has a fixed orientation throughout the ordinary interval. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {ι : Type} {m : ι → ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {u : ℝ}

def Plane (I : Set ℝ) (q : ℝ → Row ι ℝ) :=
  ∃ n : V ℝ, n ≠ 0 ∧ ∀ t∈I, ∀ i j, (q t i-q t j) ⬝ᵥ n = 0

def Tipped (x y : Row ι ℝ) :=
  ∃ i j k l, ((x j-x i) ⨯₃ (x k-x i)) ⬝ᵥ (y l-y i) ≠ 0

theorem in_plane {n : V ℝ} (ne : n ≠ 0) (q : Row ι ℝ) :
    Linked (Equiv.refl ι) n true q ↔ ∀ i j, (q i-q j) ⬝ᵥ n = 0 := by
  have nn := (dot_pos ne).ne'
  constructor
  · intro h i j
    have g := h i j
    simp only [move,ite_true,mirror,Equiv.refl_apply] at g
    have hz := sub_eq_self.mp g.symm
    have ht := (smul_eq_zero.mp hz).resolve_right ne
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp ht).resolve_right nn)).resolve_left
      (by norm_num)
  intro h i j
  simp [move,mirror,h]

theorem plane_from {n : V ℝ} {q : Row ι ℝ} {i : ι}
    (h : ∀ j, n ⬝ᵥ (q j-q i) = 0) (k l : ι) : (q k-q l) ⬝ᵥ n = 0 := by
  rw [dotProduct_comm,←sub_sub_sub_cancel_right (q k) (q l) (q i),dotProduct_sub,h,h,sub_zero]

variable [Fintype ι]

theorem Physical.plane (s : Physical m I q v) (hu : u ∈ I) {i : ι}
    {n : V ℝ} (ne : n ≠ 0) (a : ∀ j, n ⬝ᵥ (q u j-q u i) = 0)
    (b : ∀ j, n ⬝ᵥ (v u j-v u i) = 0) : Plane I q := by
  have h := s.propagate hu i (fun _ => rfl) ((in_plane ne _).mpr (plane_from a))
    ((in_plane ne _).mpr (plane_from b))
  exact ⟨n,ne,fun t ht => (in_plane ne _).mp (h t ht).1⟩

theorem Physical.tipped (s : Physical m I q v) (hu : u ∈ I) (w : Wide (q u))
    (flat : ∀ i j k l, ((q u j-q u i) ⨯₃ (q u k-q u i)) ⬝ᵥ (q u l-q u i) = 0)
    (moving : ¬Plane I q) : Tipped (q u) (v u) := by
  obtain ⟨i,j,k,h⟩ := w
  by_contra g
  apply moving
  exact s.plane hu h (flat i j k) (fun l => by_contra fun e => g ⟨i,j,k,l,e⟩)

end Four
