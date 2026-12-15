module

public import ThreeBody.SpatialNamesInput

/-! # The collision and positive separation alternatives on every launch -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Names
open Enclosures
open Nat.Partrec (Code)
open Nat.Partrec.Code
variable {c : Code} {n k : ℕ}

open Tidal.Isosceles.Example
variable {D : Set ℝ} {f : ℝ → Triple3}

def Collision (c : Code) : Prop :=
  ∃ D f, Launch c D f ∧ ∃ t ∈ Ioo (0:ℝ) 4, (f t).2.1 = (f t).2.2

def Annulus (c : Code) : Prop :=
  ∃ D f, Launch c D f ∧ Tidal.Detection.Hyperbolic bodies.physical D f

def Hit (c : Code) (n : ℕ) : Bool := Detect.stage bodies X (Y c) initial n

theorem collision_iff : Collision c ↔ ¬ (eval c 0).Dom := by
  rw [←zero_iff]
  constructor
  · rintro ⟨D,f,H,ht⟩
    exact ((launch_iff.mp H).contact_iff le_rfl).mp (by simpa only [zero_add] using ht)
  intro h
  obtain ⟨D,f,H⟩ := exists_launch c
  exact ⟨D,f,H,by simpa only [zero_add] using (launch_iff.mp H).collides h le_rfl⟩

theorem annulus_iff : Annulus c ↔ (eval c 0).Dom := by
  rw [←positive]
  have he : bodies.physical = Tidal.Isosceles.Example.system := masses_eq 0 (valid 0)
  constructor
  · rintro ⟨D,f,H,h⟩
    rw [he] at h
    exact (launch_iff.mp H).annulus.mp h
  intro h
  obtain ⟨D,f,H⟩ := exists_launch c
  refine ⟨D,f,H,?_⟩
  rw [he]
  exact (launch_iff.mp H).annulus.mpr h

theorem hit_iff : (∃ n, Hit c n = true) ↔ Annulus c := by
  constructor
  · intro h
    obtain ⟨D,f,H⟩ := exists_launch c
    exact ⟨D,f,H,(Detect.detects_iff initial H).mpr h⟩
  rintro ⟨D,f,H,h⟩
  exact (Detect.detects_iff initial H).mp h

theorem every_launch (H : Launch c D f) :
    ((∀ t ∈ D, Sundman.ordinary (f t)) ↔ Annulus c) ∧
    (∀ s ≥ 0, (∃ t ∈ Ioo s (s+4), (f t).2.1 = (f t).2.2) ↔ Collision c) := by
  have i := launch_iff.mp H
  rw [annulus_iff,←positive,collision_iff,←zero_iff]
  refine ⟨⟨?_,fun h _ ht => i.safe h ht⟩,fun _ h => i.contact_iff h⟩
  intro h he
  obtain ⟨t,ht,hz⟩ := i.collides he le_rfl
  have hh := ((ordinary_edges _).mp (h t (i.times ht.1.le))).2.1
  exact hh (sub_eq_zero.mpr hz.symm)

end Names

end ThreeBody.Space
