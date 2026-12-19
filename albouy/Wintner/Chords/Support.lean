module

public import Chords.Box
public import Chords.Rebase

/-! The third point at each end of a side must be at the same transverse height. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype ι] [Roots F] {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

omit [IsStrictOrderedRing F] in
theorem SystemOn.other (S : SystemOn D q m) (a b d : ι) :
    ∃ i, i≠a ∧ i≠b ∧ i≠d := by
  classical
  by_contra! h
  have e : (univ:Finset ι) ⊆ {a,b,d} := by
    intro i _
    by_cases g : i=a
    · simp [g]
    by_cases f : i=b
    · simp [f]
    simp [h i g f]
  have t := (card_le_card e).trans (card_insert_le a {b,d})
  have d' := card_insert_le b {d}
  rw [card_singleton] at d'
  rw [card_univ] at t
  have z := S.count
  omega

namespace Wedge
variable (p : Wedge D q a b c x y) (S : SystemOn D q m)
include p S

theorem far : ∃ d, 0<y d ∧ ∀ i, 0≤1-x i+(x d-1)/y d*y i := by
  classical
  let U := univ.filter fun i => 0<y i
  have s : c∈U := by simp [U,p.cy]
  obtain ⟨d,g,r⟩ := exists_max_image U (fun i => (x i-1)/y i) ⟨c,s⟩
  refine ⟨d,(mem_filter.mp g).2,fun i => ?_⟩
  rcases (p.py i).eq_or_lt with f|f
  · rcases p.floor S f.symm with e|e
    · rw [e,p.ay,p.ax];simp
    rw [e,p.by0,p.bx];simp
  have h := (div_le_iff₀ f).mp (r i (mem_filter.mpr ⟨mem_univ i,f⟩))
  linarith

theorem outward (u : 0<y d) (g : ∀ i, 0≤1-x i+(x d-1)/y d*y i) :
    1 ≤ x d ∧ y d=1 := by
  have w := p.next u g
  have n : d≠b := by intro r;rw [r,p.by0] at u;exact lt_irrefl _ u
  rcases p.box S d with z|z|z
  · contradiction
  · have t : (x d-1)/y d= -1 := (div_eq_iff u.ne').mpr (by linarith)
    obtain ⟨i,ia,ib,id⟩ := S.other a b d
    have l : x i + y i=1 := by
      rcases p.box S i with h|h|h
      · contradiction
      · exact h
      have f := g i
      rw [t] at f
      linarith
    have h := w.wall S (i:=i) (by rw [t];linarith)
    exact False.elim (h.elim id ia)
  have k : c≠a := by
    intro h;have t := p.ax;rw [←h,p.cx] at t;exact zero_ne_one t
  have f := div_nonneg (sub_nonneg.mpr z.1) u.le
  have t := w.box S c
  simp only [p.cx,sub_zero,p.cy,mul_one,k,false_or] at t
  refine ⟨z.1,le_antisymm ?_ z.2⟩
  rcases t with h|h
  · linarith [one_div_pos.mpr u]
  simpa using (le_div_iff₀ u).mp h.2

end Wedge
end Chords
