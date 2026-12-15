module

public import ThreeBody.SpaceFlyoutTuneCofinal

/-! # From two computable launch parameters to an observation of the limit -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Arithmetic Burrau
open Tidal.Shooting
open Tidal.Shooting.Tilt (mass initial base normal)
namespace Enclosures
namespace Tune
open Detect (cut cut_in)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {z : ℝ → Phase}
  {p k l e t s r : ℝ} {a : Number} {i j m n b : ℕ} {u : ℚ}
variable {c : Number}

def data (a c : Number) := (unit.initial X (speed a c) valid).input

lemma data_ok (a c : Number) :
    ∃ z, Start mass initial (Tilt.velocity a.val c.val) z ∧
    let e := cost a.val c.val
    Describes (data a c) mass e (width mass e) (pack (z 0) 0) := by
  have hh := Detect.describes unit X (speed a c) valid
  unfold Detect.DescribesInitial at hh
  rw [system_eq,x_eq,speed_eq] at hh
  exact hh

theorem usable (a c : Number) : Reading.Usable (data a c) :=
  (Detect.describes unit X (speed a c) valid).usable

/-- A single trial at index m, precision n. Returns a rational
approximation to the signed spin at infinity if it succeeds. -/
def probe (a c : Number) (b m n : ℕ) : Option ℚ :=
  read (b+1) n (Detect.rowAt Circuit.prepared (data a c) (usable a c) (cut m) (cut_in m) n)

theorem probe_ok (ha : 1 ≤ a.val) (hc : |c.val| ≤ 1/100)
    (h : probe a c b m n = some u) :
    |Slow.target a.val c.val - (u:ℝ)| ≤ (Search.noise b:ℝ) := by
  obtain ⟨z,H,hd⟩ := data_ok a c
  exact localized H ha hc (m:=m) (read_ok (Detect.rowAt_ok hd H.motion.series
    Circuit.prepared (usable a c) (cut_in m) n) h)

theorem probe_late (ha : 1 ≤ a.val) (hc : |c.val| ≤ 1/100) (b : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, (probe a c b m n).isSome = true := by
  obtain ⟨z,H,hd⟩ := data_ok a c
  have hv := H.motion.series
  filter_upwards [eventually_ready H ha hc (b+1)] with m hm
  let h := usable a c
  let v := Circuit.prepared
  have hr := Detect.rawRow_ok (h.consistent v (cut_in m))
    (Reading.computes hd hv (h.ready v) (cut_in m))
  filter_upwards [read_complete hr (hv.positive _ (Reading.interior (cut_in m))) hm] with n hn
  rw [probe,Detect.rowAt,Detect.single_eq]
  exact hn

end Tune
end Enclosures

end ThreeBody.Space
