module

public import ThreeBody.SpaceNewtonEventBoth

/-! # A unique closest approach over the full closed physical interval. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

variable {m : Report} {ms : List Report} {gs : List Panel}

open Enclosures (Problem)
variable {P₀ : Problem} {h₀ : P₀.Valid} {T γ eQ eV : ℚ}

open Enclosures.TestFlight (problem)

theorem fifth_upper : (records.get (4 : Fin 7)).upper < 9/1000 := by
  change ((8528457156564883:ℚ)+3)/10^18 < 9/1000
  norm_num

theorem others_lower : ∀ i : Fin 7, i ≠ 4 → 9/1000 < (records.get i).lower := by
  intro i hi
  fin_cases i
  · change (9:ℚ)/1000 < (9704654227284321-3)/10^18
    norm_num
  · change (9:ℚ)/1000 < (571448962833165672-3)/10^18
    norm_num
  · change (9:ℚ)/1000 < (61151195567859599-3)/10^18
    norm_num
  · change (9:ℚ)/1000 < (103244195385502553-3)/10^18
    norm_num
  · exact (hi rfl).elim
  · change (9:ℚ)/1000 < (461677399588835071-3)/10^18
    norm_num
  · change (9:ℚ)/1000 < (165601587256027477-3)/10^18
    norm_num

theorem ordered_pairs :
    records.map Report.label = [.bc,.ac,.bc,.ac,.bc,.ac,.bc] := rfl

lemma fifth_lt {τ : Fin 7 → ℝ} (he : Enumeration F 0 12 records τ) :
    distance F .bc (τ 4) < 9/1000 := by
  have hu : ((records.get (4 : Fin 7)).upper:ℝ) < 9/1000 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr fifth_upper
  exact (he.bounds (4 : Fin 7)).2.2.trans hu

lemma other_gt {τ : Fin 7 → ℝ} (he : Enumeration F 0 12 records τ)
    (i : Fin 7) (hi : i ≠ 4) :
    9/1000 < distance F (records.get i).label (τ i) := by
  have hl : (9:ℝ)/1000 < (records.get i).lower := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr (others_lower i hi)
  exact hl.trans (he.bounds i).2.1

/-- The fifth report is globally closest, even allowing either endpoint
and times that do not meet the definition of a local minimum. -/
def Closest (F : ℝ → Triple3) (i : Pair) (t : ℝ) :=
  ∀ p, ∀ x ∈ Icc (0:ℝ) 12, (p ≠ i ∨ x ≠ t) → distance F i t < distance F p x

theorem closest {τ : Fin 7 → ℝ} (he : Episodes F 0 12 records τ) (hl : Safe F 0)
    (hr : Safe F 12) : Closest F .bc (τ 4) := by
  intro q x hx hne
  have hs := fifth_lt he.toEnumeration
  by_cases hd : distance F q x < 3/5
  · have hm : x ∈ CloseTimes F 0 12 :=
      ⟨⟨lt_of_le_of_ne hx.1 (by intro e; exact hd.not_ge (by rw [← e]; exact hl q)),
        lt_of_le_of_ne hx.2 (by intro e; exact hd.not_ge (by rw [e]; exact hr q))⟩,q,hd⟩
    obtain ⟨i,hi⟩ := he.all x hm
    have hc := mem_connectedComponentIn hm
    rw [hi] at hc
    have hq := (he.pair i x hc q).mp hd
    subst q
    by_cases h : i = (4 : Fin 7)
    · subst i
      exact he.minimum (4 : Fin 7) x hc (hne.resolve_left (by exact not_not.mpr rfl))
    have hv := hs.trans (other_gt he.toEnumeration i h)
    by_cases hxt : x = τ i
    · rwa [hxt]
    exact hv.trans (he.minimum i x hc hxt)
  exact (hs.trans (by norm_num : (9:ℝ)/1000 < 3/5)).trans_le (le_of_not_gt hd)

end Newton

end ThreeBody.Space
