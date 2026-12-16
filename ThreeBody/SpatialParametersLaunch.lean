module

public import ThreeBody.SpatialParametersQuery

/-! # A continuum of physical motions gives the very same sequence of adaptive replies -/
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
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Parameters
open MeasurementDimension
open Lift.Sparse
variable {a b : Params} {j : Data}

variable {m : ℕ} {F₀ : Sensor} {U : Set Params} {X : Trial t}
  {k : ℕ} {out : List ℝ}

def signal (X : Trial t) := Sweep.readings X.size t

/-- Each trial is global, starts with separate bodies and has its first
collision at the assigned positive time. The momenta and contact data
are those of the prescribed open patch. -/
def First (U : Set Params) (G : ℝ) (X : Trial t) : Prop :=
  X.mass.G=G ∧ X.life=univ ∧ 0<t ∧ X.hit ∧ 0 < X.spin ∧
    (∀ u∈Ico 0 t, Sundman.ordinary (X.path u)) ∧
    ∃ a∈U, signal X=record (data a)

lemma launch (ha : a∈U) (hd : U⊆domain) (hg : 0<G) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ X : Trial t,
      First U G X ∧ signal X=record (data a) := by
  have hi := possible (hd ha)
  obtain ⟨M,R,ℓ,hM,_,hs⟩ := hi.provide hg
  filter_upwards [hs] with t ht
  obtain ⟨Q,V,D,f,j⟩ := ht
  have he : signal j.trial=record (data a) := funext j.whole.reads
  refine ⟨j.trial,⟨hM,j.global (active (hd ha)),j.run.positive,j.hit,?_,
    fun _ h => (j.run.before _ h).2,a,ha,he⟩,he⟩
  rw [←j.whole.square,spin]
  exact mul_pos (pow_pos hi.size _) (sub_pos.mpr (active (hd ha)))

def AtValue (F₀ : Sensor) (U : Set Params) (G : ℝ) (m : ℕ) (out : List ℝ)
    (k : ℕ) (u t : ℝ) : Prop :=
  ∃ X : Trial t, First U G X ∧ result F₀ (signal X) m=out ∧ signal X k=u

/-- With any prescribed positive gravity, all values in a real interval
are realized. Here the time range can depend on the value. -/
theorem physical_interval (hm : m<9) (ho : IsOpen U) (hu : U.Nonempty) (hd : U⊆domain)
    (hf : Regular F₀ U) (hg : 0<G) :
    ∃ k∈Sparse.nine, ∃ (out : List ℝ) (c d : ℝ), c<d ∧
      ∀ u∈Icc c d, ∀ᶠ t in 𝓝[>] (0:ℝ), AtValue F₀ U G m out k u t := by
  obtain ⟨k,hk,b,c,d,hl,h⟩ := interval hm ho hu hd hf
  refine ⟨k,hk,b,c,d,hl,?_⟩
  intro u hx
  obtain ⟨x,hx,he,hs⟩ := h u hx
  filter_upwards [launch hx hd hg] with t ht
  obtain ⟨X,hX,hc⟩ := ht
  exact ⟨X,hX,by rwa [hc],by rwa [hc]⟩

/-- At one common time a continuum is realized. The same k distinguishes
every two members, so these are inequivalent full orbits. -/
def Many (F₀ : Sensor) (U : Set Params) (G : ℝ) (m : ℕ) :=
  ∃ k∈Sparse.nine, ∃ out : List ℝ,
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Z : ℝ → Trial t,
      (∀ r, First U G (Z r)) ∧ (∀ r, result F₀ (signal (Z r)) m=out) ∧
      Function.Injective (fun r => signal (Z r) k) ∧
      ∀ r s, (Z r).same (Z s) → r=s

theorem many (hm : m<9) (ho : IsOpen U) (hu : U.Nonempty) (hd : U⊆domain)
    (hf : Regular F₀ U) (hg : 0<G) :
    Many F₀ U G m := by
  obtain ⟨k,hk,b,c,d,hl,h⟩ := physical_interval hm ho hu hd hf hg
  obtain ⟨g,hi,_,ht⟩ := Continuum.common_time hl (P:=AtValue F₀ U G m b k)
    (fun _ hx => h _ (Ioo_subset_Icc_self hx))
  refine ⟨k,hk,b,?_⟩
  filter_upwards [ht] with t h₀
  unfold AtValue at h₀
  choose Z hz using h₀
  have hinj : Function.Injective (fun r => signal (Z r) k) := by
    intro r s he
    exact hi ((hz r).2.2.symm.trans (he.trans (hz s).2.2))
  exact ⟨Z,fun _ => (hz _).1,fun _ => (hz _).2.1,hinj,
    fun _ _ he => hinj ((term_jet _ _ _ _ _).mp (he.all_orders k) k le_rfl)⟩

end Parameters
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
