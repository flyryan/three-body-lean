module

public import ThreeBody.SpaceRarityJoinDataset

/-! # Combining independently checked moduli with the height bound -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace TestZero
open Rarity.Arc

open Polynomial
/-- Uniform bound for the four inputs substituted into a cleared expression. -/
structure Sizes where
  defining : Size
  other : Size

def within (s : Size) (l : Place.Strip.Row) :=
  decide (l.length-1≤s.deg) && low (2^s.bits) l

lemma within_ok {s : Size} {l : Place.Strip.Row} (hs : within s l=true) :
    Sized (source l) s := by
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at hs
  exact ⟨(source_degree l).trans hs.1,source_low l hs.2⟩

lemma var_size : Sized Polynomial.X ⟨1,0⟩ := by
  refine ⟨by simp,fun i => ?_⟩
  rw [coeff_X]
  split <;> decide

def Sizes.result (c : Sizes) (e : Expr) : Size :=
  cost.form ⟨1,0⟩ c.other c.other c.other c.other e

def Sizes.work (c : Sizes) (e : Expr) : ℕ :=
  let m := c.defining.deg
  let n := (c.result e).deg
  width (m+n)*(m+n) + (c.result e).bits*m + c.defining.bits*n

namespace Dataset
variable {D : Dataset} {c : Sizes}

def measured (D : Dataset) (c : Sizes) :=
  within c.defining D.defining && within c.other D.share && within c.other D.time &&
    within c.other D.angle && within c.other D.denominator

theorem assessed (h : D.measured c=true) (e : Expr) :
    Sized (source D.defining) c.defining ∧ Sized (D.formed e) (c.result e) := by
  simp only [measured,Bool.and_eq_true] at h
  exact ⟨within_ok h.1.1.1.1,sizes.follow var_size (within_ok h.1.1.1.2)
    (within_ok h.1.1.2) (within_ok h.1.2) (within_ok h.2) e⟩

def joint (D : Dataset) : List ℕ → ℕ
  | [] => 1
  | i::l => Nat.lcm (D.modulus i).natAbs (joint D l)

def passes (D : Dataset) (rows : List Expr) (i : ℕ) := rows.all (D.test i)

lemma joint_dvd {l : List ℕ} {e : Expr} {rows : List Expr}
    (hf : 0<(source D.defining).natDegree)
    (ok : ∀ i ∈ l, D.passes rows i=true) (he : e ∈ rows) :
    D.joint l ∣ (resultant (source D.defining) (D.formed e)).natAbs := by
  induction l with
  | nil => exact one_dvd _
  | cons i l ih =>
    rw [joint]
    apply Nat.lcm_dvd _ (ih (fun j hj => ok j (List.mem_cons_of_mem _ hj)))
    rw [modulus,sample_eq]
    exact divisible hf (D.test_ok e i (List.all_eq_true.mp (ok i (by simp)) e he))

end Dataset
end TestZero

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
