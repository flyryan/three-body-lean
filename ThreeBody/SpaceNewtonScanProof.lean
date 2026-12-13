module

public import ThreeBody.SpaceNewtonScanFold

/-! # A streaming success gives the original trajectory, count and separator checks. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Scan
open Enclosures (Problem)

variable {P₀ : Problem} {h₀ : P₀.Valid} {L : Law} {γ T eQ eV : ℚ} {g : Panel}
  {b B₁ : Box} {gs : List Panel} {ms ns : List Report} {r : ℚ}
  {cuts : Fin (ms.length+1) → ℚ}

variable {σ₀ σ₁ σ₂ : State}

lemma Done.verified (hd : Done (laws P₀) γ (start P₀ ms cuts) gs b)
    (hp : P₀.Valid) (hg : 0 < γ) (ht : 0 < T) (hb : b.time = T)
    (hq : b.eq < eQ) (hv : b.ev < eV) :
    Newton.verify P₀ T γ eQ eV gs = some b := by
  have hn : gs ≠ [] := by
    intro he
    subst gs
    have hr := hd.panel
    simp only [Swift.walk,start,Option.some.injEq] at hr
    subst b
    exact ht.ne hb
  apply Swift.verify_ok
  unfold Swift.verify
  have he : P₀.Valid ∧ 0 < γ ∧ !gs.isEmpty ∧ gs.all (fun g => decide (γ ≤ g.gap)) :=
    ⟨hp,hg,by simpa using hn,List.all_eq_true.mpr (fun g eg => decide_eq_true (hd.gap g eg))⟩
  rw [ite_eq_left he]
  exact Option.bind_eq_some_iff.mpr ⟨b,hd.panel,by simp [hb,hq,hv]⟩

theorem accept_ok (ha : accept P₀ T γ eQ eV ms cuts gs = some B₁) :
    0 < T ∧ Newton.verify P₀ T γ eQ eV gs = some B₁ ∧
    count (origin P₀) gs ms = true ∧ splits ms cuts T gs = true := by
  obtain ⟨s,hs,hf⟩ := Option.bind_eq_some_iff.mp ha
  unfold finish at hf
  split at hf
  next hh =>
    obtain ⟨hp,hg,ht,hm,hn,hbase,hb,hc,he,hq,hv⟩ := hh
    cases hf
    have hd := fold_ok hs hm hn
    refine ⟨ht,hd.verified hp hg ht he hq hv,hd.pass,decide_eq_true ⟨hbase,hb,?_,hc⟩⟩
    intro j
    exact hd.safe _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  contradiction

theorem physical (H : P₀.Flight h₀ D F)
    (ha : accept P₀ T γ eQ eV ms cuts gs = some B₁) :
    Forecast D F B₁ T γ eQ eV ∧ ∃ τ, Episodes F 0 T ms τ := by
  obtain ⟨_,hv,hc,hs⟩ := accept_ok ha
  exact ⟨Newton.verify_ok H hv,connected_count H hv hc hs⟩

end Scan

end Newton

end ThreeBody.Space
