module

public import ThreeBody.SpaceNewtonTransportSize

/-! # Containments at either end of a transport step. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

open Local Search
variable {L : Law} {M₀ : Masses} {B₀ B₁ : Box} {g : Panel} {μ : E} {H : Square}
  {r δ ε γ eQ eV T : ℚ}

def refit (K S m : ℕ) (H : Square) (b : Box) : Box :=
  let c := fun j => ceiling K S m (block H j)
  { b with eq := max (c 0) (max (c 1) (c 2)), ev := max (c 3) (max (c 4) (c 5)) }

noncomputable def parameter (M : Masses) (L : Law) : E :=
  !₂[M.G*M.m₁ - L.a,M.G*M.m₂ - L.b,M.G*M.m₃ - L.c]

noncomputable def diff (b : Box) (F : ℝ → Triple3) (μ : E) :=
  flat (F b.time - realize b.q) (deriv F b.time - realize b.v) μ

def Tracks (K S m : ℕ) (H : Square) (b : Box) (D : Set ℝ)
    (F : ℝ → Triple3) (μ : E) : Prop :=
  (b.time:ℝ) ∈ D ∧ Sundman.ordinary (F b.time) ∧
  Supported K S m (read H) (diff b F μ)

theorem Tracks.at_box (hk : 0 < K) (hs : 0 < S)
    (hp : Tracks K S m H B₀ D F μ) : At (refit K S m H B₀) D F := by
  refine ⟨hp.1,hp.2.1,?_⟩
  have hw := hp.2.2
  unfold diff at hw
  have he := hw.row hk hs
  simp only [Holds,refit,Prod.norm_def,Rat.cast_max]
  exact ⟨max_le_max (he 0) (max_le_max (he 1) (he 2)),
    max_le_max (he 3) (max_le_max (he 4) (he 5))⟩

def bounds (a b c : ℚ) (i : Axis) : ℚ := ![a,a,a,b,b,b,c] i.1

lemma components (hp : ‖P‖ ≤ (r:ℝ)) (hv : ‖V‖ ≤ (ε:ℝ))
    (hμ : ∀ i : Fin 3, |μ i| ≤ (δ:ℝ)) (i : Axis) :
    |flat P V μ i| ≤ (bounds r ε δ i:ℝ) := by
  have h (u : E) (i : Fin 3) : |u i| ≤ ‖u‖ := PiLp.norm_apply_le u i
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at hp hv
  rcases i with ⟨j,k⟩
  fin_cases j
  · exact (h _ k).trans hp.1
  · exact (h _ k).trans hp.2.1
  · exact (h _ k).trans hp.2.2
  · exact (h _ k).trans hv.1
  · exact (h _ k).trans hv.2.1
  · exact (h _ k).trans hv.2.2
  · exact hμ k

lemma parameter_bound (h : Tight.Nearby L δ M) (i : Fin 3) :
    |parameter M L i| ≤ (δ:ℝ) := by
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

def first (S : ℕ) (b : Box) (δ : ℚ) := save (diag (allowance S 1 (bounds b.eq b.ev δ)))

theorem start (hk : 0 < K) (S : ℕ) (ha : At B₀ D F) (hn : Tight.Nearby L δ M) :
    Tracks K S 0 (first S B₀ δ) B₀ D F (parameter M L) := by
  refine ⟨ha.mem,ha.ordinary,?_⟩
  rw [first,read_save]
  exact at_start hk S (components ha.close.1 ha.close.2 (parameter_bound hn))

end Transport

end Newton

end ThreeBody.Space
