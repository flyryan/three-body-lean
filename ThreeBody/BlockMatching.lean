module

public import ThreeBody.Simultaneous
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Tactic.NormNum

/-! # Two-way matching of passages in BA9

Each input is (aᵢ,bᵢ₊₁), and the output is (aᵢ₊₁,bᵢ).
A simultaneous update draws the first coordinate from the previous
passage and the second from the next passage. The permutation is a
cyclic successor for a periodic address, or translation on ℤ.
-/
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace ThreeBody.Matching
variable {I A B : Type*} [MetricSpace A] [MetricSpace B]

abbrev Rule (A B : Type*) := A × B → A × B

/-- The two smallness requirements on the outputs are expressed in
the metric of the product. The units are those of the chosen balls. -/
def Small (R : Rule A B) :=
  ∀ x y : A × B, dist (R x) (R y) ≤ 1/3 * dist x y

def assign (s : I ≃ I) (R : I → Rule A B) (u : I → A × B) (i : I) : A × B :=
  ((R (s.symm i) (u (s.symm i))).1, (R (s i) (u (s i))).2)

/-- A match is an exact equality of both shared endpoint coordinates. -/
def Matches (s : I ≃ I) (R : I → Rule A B) (u : I → A × B) :=
  ∀ i, R i (u i) = ((u (s i)).1, (u (s.symm i)).2)

omit [MetricSpace A] [MetricSpace B] in
theorem fixed_iff (s : I ≃ I) (R : I → Rule A B) (u : I → A × B) :
    assign s R u = u ↔ Matches s R u := by
  constructor
  · intro h i
    apply Prod.ext
    · simpa only [assign, s.symm_apply_apply] using
        congrArg Prod.fst (congrFun h (s i))
    simpa only [assign,s.apply_symm_apply] using
      congrArg Prod.snd (congrFun h (s.symm i))
  intro h
  funext i
  simp only [assign,h _,s.apply_symm_apply,s.symm_apply_apply,Prod.mk.eta]

theorem neighbors {R T : I → Rule A B} {u v : I → A × B} {i : I} {d : ℝ}
    (s : I ≃ I) (h : ∀ j, Small (R j))
    (l : R (s.symm i) = T (s.symm i)) (r : R (s i) = T (s i))
    (p : dist (u (s.symm i)) (v (s.symm i)) ≤ d)
    (n : dist (u (s i)) (v (s i)) ≤ d) :
    dist (assign s R u i) (assign s T v i) ≤ 1/3*d := by
  have prev := (h (s.symm i) _ _).trans (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 1/3))
  have next := (h (s i) _ _).trans (mul_le_mul_of_nonneg_left n (by norm_num : (0:ℝ) ≤ 1/3))
  rw [Prod.dist_eq] at prev next ⊢
  dsimp only [assign]
  rw [← l,← r]
  exact max_le (max_le_iff.mp prev).1 (max_le_iff.mp next).2

variable {D : ℝ} (d0 : 0 ≤ D) (size : ∀ a b : A × B, dist a b ≤ D)
variable (s : I ≃ I) {R : I → Rule A B} (h : ∀ i, Small (R i))
include d0 size h

theorem joint : Uniform (assign s R) (1/3) D := by
  refine ⟨by norm_num,by norm_num,d0,size,?_⟩
  intro u v d _ b i
  exact neighbors s h rfl rfl (b _) (b _)

theorem close [CompleteSpace A] [CompleteSpace B] [Nonempty A] [Nonempty B] :
    ∃! u, Matches s R u := by
  simp only [← fixed_iff]
  exact (joint d0 size s h).solve

theorem approach {u : I → A × B} (hu : Matches s R u) (z : I → A × B) (n : ℕ) (i : I) :
    dist ((assign s R)^[n] z i) (u i) ≤ D * (1/3)^n :=
  (joint d0 size s h).error ((fixed_iff s R u).mpr hu) n z i

omit d0 h in
/-- If two infinite codes agree on the n surrounding passages on both
sides of a section, their states there are exponentially close. -/
theorem locality {R T : ℤ → Rule A B} (hR : ∀ i, Small (R i))
    {u v : ℤ → A × B} (hu : Matches (Equiv.addRight 1) R u)
    (hv : Matches (Equiv.addRight 1) T v)
    (n : ℕ) (i : ℤ) (agree : ∀ j, i - n ≤ j → j ≤ i + n → R j = T j) :
    dist (u i) (v i) ≤ D * (1/3)^n := by
  induction n generalizing i with
  | zero => simpa using size (u i) (v i)
  | succ n ih =>
    have left := ih (i-1) (fun j a b => agree j (by omega) (by omega))
    have right := ih (i+1) (fun j a b => agree j (by omega) (by omega))
    have p : R (i-1) = T (i-1) := agree _ (by omega) (by omega)
    have q : R (i+1) = T (i+1) := agree _ (by omega) (by omega)
    have est := neighbors (T := T) (u := u) (v := v) (i := i)
      (Equiv.addRight 1) hR p q left right
    rw [(fixed_iff _ _ _).mpr hu,(fixed_iff _ _ _).mpr hv] at est
    rw [pow_succ,← mul_assoc,mul_comm _ ((1:ℝ)/3)]
    exact est

end ThreeBody.Matching
