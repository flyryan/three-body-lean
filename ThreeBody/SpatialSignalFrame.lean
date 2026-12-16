module

public import ThreeBody.SpatialSignalCompare
public import ThreeBody.SpatialFlight

/-! # The 26 scalar generators for the enlarged Newtonian phase space -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open ThreeBody.Release
open scoped RealInnerProductSpace

/-- Three masses and the gravitational constant travel with the phase point.
Neither center nor momentum nor energy is assumed fixed. -/
structure Point where
  M : Masses
  Q : Triple3
  V : Triple3

def sample (M : Masses) (f : ℝ → Triple3) (t : ℝ) : Point :=
  ⟨M,f t,deriv f t⟩

def ab (s : Triple3) := s.2.1-s.1
def bc (s : Triple3) := s.2.2-s.2.1
def ac (s : Triple3) := s.2.2-s.1

abbrev ScalarFn := Point → ℝ
abbrev VectorFn := Point → E

def components (v : VectorFn) : Set ScalarFn := range (fun i : Fin 3 => fun z => v z i)

def generators : Set ScalarFn :=
  {fun z => z.M.m₁, fun z => z.M.m₂, fun z => z.M.m₃, fun z => z.M.G,
   fun z => z.M.total⁻¹, fun z => ‖ab z.Q‖⁻¹, fun z => ‖bc z.Q‖⁻¹, fun z => ‖ac z.Q‖⁻¹} ∪
  components (fun z => z.Q.1) ∪ components (fun z => z.Q.2.1) ∪
  components (fun z => z.Q.2.2) ∪ components (fun z => z.V.1) ∪
  components (fun z => z.V.2.1) ∪ components (fun z => z.V.2.2)

lemma generators_finite : generators.Finite := by
  unfold generators components
  repeat' first | apply Set.Finite.union | apply Set.Finite.insert
  all_goals first | apply Set.finite_singleton | apply Set.finite_range

def ringOf := Algebra.adjoin ℝ generators

def Poly (h : ScalarFn) : Prop := h ∈ ringOf

def Vec (u : VectorFn) : Prop := ∀ i : Fin 3, Poly (fun z => u z i)

lemma base {h : ScalarFn} (hh : h ∈ generators) : Poly h :=
  Algebra.subset_adjoin hh

lemma coords {v : VectorFn} (hv : components v ⊆ generators) : Vec v :=
  fun i => base (hv ⟨i,rfl⟩)

end ThreeBody.Space.Signal
