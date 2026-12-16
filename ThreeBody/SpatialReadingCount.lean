module

public import ThreeBody.SpatialReadingSelect

/-! # The dictionary between observations and derivatives of the regularized clock -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
variable {q : ℝ → ℝ} {α β γ δ ε : ℝ} {A₁ A₂ : Imprint} {r₁ r₂ v₁ v₂ : ℝ}

/-- Exactly which observations can be recovered from the derivatives
through a given order. The first three entries occur by order four.
The remaining six enter in degrees 6, 8, 9, 10, 12 and 13. -/
def Prefix (m : ℕ) (A : Imprint) (b v : ℝ) (B : Imprint) (c w : ℝ) :=
  A.size=B.size ∧ A.expansion=B.expansion ∧ A.residue=B.residue ∧
  (6≤m → A.finite=B.finite) ∧ (8≤m → A.even=B.even) ∧ (9≤m → A.odd=B.odd) ∧
  (10≤m → A.stretch=B.stretch) ∧ (12≤m → b=c) ∧ (13≤m → v=w)

theorem prefix_iff {m : ℕ} (hl : 4≤m) (hr : m≤13)
    (j : RecordAt p s) (k : RecordAt q t)
    (hp : Inclination A₁ r₁ v₁ p s) (hq : Inclination A₂ r₂ v₂ q t)
    (ha : 0 < A₁.residue) :
    Jet m p s q t ↔ Prefix m A₁ r₁ v₁ A₂ r₂ v₂ := by
  obtain ⟨n,rfl⟩ : ∃ n, m=n+4 := ⟨m-4,by omega⟩
  obtain ⟨x,hx,he⟩ := positive_cube ha
  have hn : n≤9 := by omega
  have hi := fun (h : Jet (n+4) p s q t) =>
    tendsto_nhds_unique ((h.mono hl).pulse j k ⟨ha,hp.2.2.residue⟩).2 hq.2.2.residue
  rw [jet_iff_read j k] at hi
  rw [jet_iff_read j k,Prefix,hp.1,hq.1,hp.2.1,hq.2.1]
  have h₁ : (6≤n+4)↔(2≤n) := by omega
  have h₂ : (8≤n+4)↔(4≤n) := by omega
  have h₃ : (9≤n+4)↔(5≤n) := by omega
  have h₄ : (10≤n+4)↔(6≤n) := by omega
  have h₅ : (12≤n+4)↔(8≤n) := by omega
  have h₆ : (13≤n+4)↔(9≤n) := by omega
  rw [h₁,h₂,h₃,h₄,h₅,h₆]
  constructor
  · intro h
    have heq := hi h
    exact ⟨h.1,h.2.1,heq,(Compare.read_until hn hp hq heq he hx.ne').mp h.2.2⟩
  rintro ⟨hs,ht,heq,h⟩
  exact ⟨hs,ht,(Compare.read_until hn hp hq heq he hx.ne').mpr h⟩

lemma Prefix.ten {m : ℕ} (hl : 10≤m) (hr : m<12) :
    Prefix m A₁ r₁ v₁ A₂ r₂ v₂ ↔ A₁=A₂ := by
  have he : ¬13≤m := by omega
  cases A₁
  cases A₂
  simp [Prefix,show 6≤m by omega,show 8≤m by omega,show 9≤m by omega,hl,
    not_le.mpr hr,he]

lemma Prefix.twelve : Prefix 12 A₁ r₁ v₁ A₂ r₂ v₂ ↔ A₁=A₂ ∧ r₁=r₂ := by
  cases A₁
  cases A₂
  norm_num [Prefix,and_assoc]

end ThreeBody.Space.Tidal.LongRange.Impact
