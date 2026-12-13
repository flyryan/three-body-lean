module

public import ThreeBody.SpatialDirectionalPlan

/-! # Guaranteed position queries on the interval selected by the input test -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

namespace Shared

variable {j' n : ℕ} {C : Cache Sphere} {back₀ : Bool} {R₀ : ℝ}

open Enclosures Arithmetic

variable {d₀ : Problem} {tol : ℚ}

/-- The real-valued formula specifies the plan. The table and the
time queries themselves use the executable rational program. -/
def directionalPlan (d : Problem) (h : d.Valid) (T a : ℝ) (ε : ℚ) :=
  ofFloor (d.system h).physical (Search.realize d.X) (Search.realize d.V)
    (chart d h) T ((ε/2:ℚ):ℝ) a

def Serves (d : Problem) (h : d.Valid) (T : ℝ) (ε : ℚ) (P : Plan) :=
  ∀ c : Circuit.Plan, ∃ σ, buildStore P c d = some σ ∧ σ.vectors = uniqueCost P ∧
    2*P.steps+1 ≤ σ.runs ∧ ∀ t : ℚ, (t:ℝ) ∈ Icc (min 0 T) (max 0 T) →
      ∃ v y, readShort P σ d t ε = some (v,y) ∧
        ∀ D f, d.Flight h D f →
          (t:ℝ) ∈ D ∧ ‖f t - Search.realize y‖ < (ε:ℝ)

theorem safe_table (h : d₀.Valid) (he : 0 < tol)
    (hs : Safe (d₀.system h).physical (Search.realize d₀.X) (Search.realize d₀.V) T a) :
    Serves d₀ h T tol (directionalPlan d₀ h T a tol) := by
  let P := directionalPlan d₀ h T a tol
  intro c
  obtain ⟨σ,hσ,hread,ha,hv,hn⟩ := built h P c
  refine ⟨σ,hσ,hv,hn,fun t ht => ?_⟩
  have hh := size_lookup hs (chart_covers h) (show 0 < tol/2 by positivity) rfl ha ht
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hh
  have hh' : readStore P σ d₀ t (tol/2) = some (absolute d₀ t w.2.1) := by
    rw [readStore,fastQuery_eq hread,←lookup]
    exact congrArg (Option.map _) hw
  have eq := short_eq P σ d₀ t he
  rw [hh',Option.map_some] at eq
  obtain ⟨⟨i,y⟩,hy,_⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨_,h₁⟩ := short_ok hσ hy
  exact ⟨i,y,hy,h₁⟩

def estimated (d : Problem) (h : d.Valid) (T : ℝ) :=
  predicted (d.system h).physical (Search.realize d.X) (Search.realize d.V) T

/-- The parabolic test has no restriction on angular momentum, energy,
ordering, shape, or the direction of time. -/
theorem quadratic_table (h : d₀.Valid) (he : 0 < tol) (ha : 0 < estimated d₀ h T) :
    Serves d₀ h T tol (directionalPlan d₀ h T (estimated d₀ h T) tol) :=
  safe_table h he (predicted_safe ha)

end Shared

end Horizon

end ThreeBody.Space
