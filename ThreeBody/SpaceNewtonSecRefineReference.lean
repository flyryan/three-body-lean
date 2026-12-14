module

public import ThreeBody.SpaceNewtonSecRefineWindow

/-! # Match every verified scalar recalibration to the same ordered physical readings. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

variable (hg : Paid C b₁ g r₁) (hc : Checked C m b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (HF : Dynamics M F) (HG : Dynamics M G)
  (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hb : Together C.size m b₁ x y F G)

open Recover

namespace Refine
variable {N b₀' : ℕ} {f₀ f' : Index → ℚ} {a₀ a₁ : Index → ℝ}
  {i₁ i₂ : Index} {p₁ q₁ : ℚ} {η₀ δ₀ : ℝ}
  {τ₀ d₀ : Fin 7 → ℝ} {s₀ : Finset Index}

variable {ms : List Report} {h₇ : ts.length = 7} {τ : Fin ts.length → ℝ}
  {σ : Fin ms.length → ℝ} {γ eQ eV : ℚ} {gs : List Panel}
  {cuts : Fin (ms.length+1) → ℚ} {B₁ : Box}

lemma match_rows (hu : Listing R F x s t ts τ) (hv : Enumeration F s t ms σ)
    (h : ms.length = ts.length) (j : Fin ts.length) :
    (ms.get (j.cast h.symm)).label = (ts.get j).label ∧ σ (j.cast h.symm) = τ j := by
  choose f hl ht using fun k => (hv.exact_iff _ _).mp
    ⟨hu.inside k,(hu.correct k).visit⟩
  have h₀ : StrictMono (fun i => (f i).cast h) := by
    intro i k hik
    have he : f i < f k := hv.strict.lt_iff_lt.mp (by rw [ht,ht]; exact hu.strict hik)
    exact he
  have hj : f j = j.cast h.symm := Fin.ext (congrArg (@Fin.val ts.length) (congrFun h₀.eq_id j))
  rw [←hj]
  exact ⟨hl j,ht j⟩

theorem report_ok (hr : ready N ms = true)
    (hu : Listing R F x s t ts τ) (hv : Enumeration F s t ms σ)
    (h₇ : ts.length = 7) (i : Index) :
    |(value ms i:ℝ)-readings ts h₇ F τ i| ≤ bit N := by
  have hm : ms.length = 7 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hr).1
  let j := (row i).cast h₇.symm
  have h := hm.trans h₇.symm
  obtain ⟨hl,ht⟩ := match_rows hu hv h j
  have hh := hv.bounds (j.cast h.symm)
  rw [ht] at hh
  have he := observed_ok hr i (j.cast h.symm).isLt hh
  change |(value ms i:ℝ)-output i (ms.get (j.cast h.symm)).label F (τ j)| ≤ _ at he
  rw [hl] at he
  exact he

open Enclosures.TestFlight (problem flight_iff)

/-- No forward-oracle assumption for this call. The point-specific
rational acceptance and the family listing are sufficient. -/
theorem reference_ok (hr : ready N ms = true)
    (ha : Scan.accept (problem p₁) 12 γ eQ eV ms cuts gs = some B₁)
    (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities p₁) D F)
    (hu : Listing R F x 0 12 ts τ) (h₇ : ts.length = 7) (i : Index) :
    |(value ms i:ℝ)-readings ts h₇ F τ i| ≤ bit N := by
  obtain ⟨_,σ,hw⟩ := Scan.physical ((flight_iff _ _ _).mpr H) ha
  rw [Rat.cast_ofNat] at hw
  exact report_ok hr hu hw.toEnumeration h₇ i

end Refine

end Ribbon.Sec

end Newton

end ThreeBody.Space
