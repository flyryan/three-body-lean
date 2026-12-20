module

public import LineOpen.Rows

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}
variable {m : Vec ℝ} {x y l a b δ t p g s : ℝ}
local notation "X₀" => (sites x y)
local notation "T₀" => (EqualStep.shape δ t)
local notation "M₀" => (gravity m X₀)
local notation "H₀" => (pair m X₀)
variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]

/-- Projective coordinates can be chosen inside the field of the
observations. Dividing by a coordinate with residue one replaces the
unspecified scale by the reciprocal of an actual observation. -/
theorem normalize_known (W : Window α) (A : ValuationSubring ℝ)
    {ι : Type} [Fintype ι] (f : ι→ℝ) (known : ∀ i, Known W (f i))
    (hn : ∃ i, f i≠0) :
    ∃ s : ℝ, s≠0 ∧ Known W s ∧ ∃ u : ι→FieldAt A,
      (∀ i, Over A (s*f i) (u i)) ∧ ∃ i, u i=1 := by
  obtain ⟨r,hr,u,k,j,hj⟩:=LineGuard.scale A f hn
  have e := k j
  rw [hj] at e
  have c := e.nonzero one_ne_zero
  refine ⟨(f j)⁻¹,inv_ne_zero (right_ne_zero_of_mul c),(known j).inv,u,?_,j,hj⟩
  intro i
  have b := (k i).div e one_ne_zero
  rw [mul_div_mul_left _ _ hr,div_one,div_eq_mul_inv,mul_comm] at b
  exact b

namespace Lift

theorem unit (f : Lift W m x y l a b δ t p g)
    (h : GridAt A m X₀ l) {r s : FieldAt A} (d : Over A δ r) (e : Over A t s)
    (ne : r≠0 ∨ s≠0) : r≠0 := by
  intro z
  have hs := ne.resolve_left (not_not.mpr z)
  by_cases hb : b=0
  · have C := (h.ob_images d e).eq Over.zero (f.low.2.2 hb)
    apply hs
    rcases roots3 C with q|q|q <;> rw [q,z,mul_zero]
  · have C := (h.bend_images d e).eq Over.zero ((mul_eq_zero.mp f.low.1).resolve_left hb)
    apply hs
    rcases roots2 C with q|q <;> rw [q,z,mul_zero]

theorem normal (f : Lift W m x y l a b δ t p g) (h : GridAt A m X₀ l) :
    ∃ a' t' p' g', ∃ s : FieldAt A, Lift W m x y l a' b 1 t' p' g' ∧ Over A t' s := by
  obtain ⟨-,kd,kt,-⟩:=f.known
  obtain ⟨r,nr,kr,c,w,j,y₁⟩:=normalize_known W A (![δ,t] : Fin 2 → ℝ)
    (by intro i; fin_cases i; exact kd; exact kt)
    (by
      rcases f.depth with h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩)
  have u := f.adjust kr nr
  have d : Over A (r*δ) (c 0) := w 0
  have e : Over A (r*t) (c 1) := w 1
  have n := u.unit h d e (by
    fin_cases j
    · left; exact y₁ ▸ one_ne_zero
    · right; exact y₁ ▸ one_ne_zero)
  have v := d.nonzero n
  have g₁ := u.adjust (kr.mul kd).inv (inv_ne_zero v)
  rw [inv_mul_cancel₀ v] at g₁
  exact ⟨_,_,_,_,_,g₁,(d.inv n).mul e⟩

end Lift

end LineOpen
