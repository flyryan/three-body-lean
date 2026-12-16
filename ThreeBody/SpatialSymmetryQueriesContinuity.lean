module

public import ThreeBody.SpatialSymmetryQueriesPatch

/-! # Stability of each individual even reading near the radial limit -/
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


namespace SymmetryQueries
open OddTest
variable {j : Data} {X : Trial t} {m : ℕ} {l : ℝ}

open Metric MvPolynomial

abbrev Point := ℝ × ℝ × ℝ
def atPoint (x : Point) := patch x.1 x.2.1 x.2.2
def value (n : ℕ) (x : Point) := record (atPoint x) n

lemma coordinate (k : Fin 11) : Continuous (fun v : Point => Formula.vector (atPoint v) k) := by
  fin_cases k <;> simp [atPoint,patch,Formula.vector,Matrix.cons_val] <;> fun_prop

lemma evaluation (P : Formula.Poly) (f : Point → Formula.Slot → ℝ)
    (hf : ∀ k, Continuous (fun x => f x k)) :
    Continuous (fun x => aeval (f x) P) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp only [aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p n hp => simp only [map_mul,aeval_X]; exact hp.mul (hf n)

theorem continuous (n : ℕ) : Continuous (value n) := by
  let f := fun z => Formula.instanceAt (atPoint z) (atPoint 0)
  have hf (k : Formula.Slot) : Continuous (fun z => f z k) := by
    rcases k with ⟨_|_,m⟩
    · exact coordinate m
    exact continuous_const
  have h := evaluation (Formula.difference n) f hf
  have he : (fun x => aeval (f x) (Formula.difference n)+record (atPoint 0) n)=
      value n := by
    ext x
    rw [show f x=Formula.instanceAt (atPoint x) (atPoint 0) by rfl,
      Formula.evaluate,sub_add_cancel]
    rfl
  rw [←he]
  exact h.add continuous_const

def target (n : ℕ) : ℝ :=
  if n=0 then 1 else if n%2=1 ∨ n=2 then 0 else record RadialLimit.limit n

def Ready (x : ℝ) (n : ℕ) :=
  ∀ a b : ℝ, Near x a b → (n%2=1 → record (patch x a b) n=0) →
    ∃ c : ℝ, 0<c ∧ c*record (patch x a b) n=target n

lemma sign (hn : 4≤n) (he : n%2=0) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), Ready x n := by
  let v := record RadialLimit.limit n
  have hv : 0<v*v := mul_self_pos.mpr (RadialLimit.nonvanishing hn he)
  have heq : value n 0=v := by
    change record (patch 0 0 0) n=v
    rw [origin]
  have hc : ∀ᶠ z in 𝓝 (0:Point), 0<v*value n z :=
    ((continuous n).const_mul v).continuousAt.eventually
      (lt_mem_nhds (by change 0<v*value n 0;rw [heq];exact hv))
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hc
  filter_upwards [Ioo_mem_nhdsGT hr] with x hx a b j _
  have hl : (x,a,b)∈ball (0:Point) r := by
    simp only [mem_ball,Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,
      sub_zero,max_lt_iff,abs_of_pos hx.1]
    exact ⟨hx.2,by linarith [hx.1,hx.2,j.first],by linarith [hx.1,hx.2,j.second]⟩
  have hp : 0<v*record (patch x a b) n := hu hl
  have ht : record (patch x a b) n≠0 := right_ne_zero_of_mul hp.ne'
  refine ⟨v/record (patch x a b) n,?_,?_⟩
  · exact div_pos_iff.mpr (mul_pos_iff.mp hp)
  rw [div_mul_cancel₀ _ ht,target,ite_eq_right (by omega),ite_eq_right (by omega)]

end SymmetryQueries
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
