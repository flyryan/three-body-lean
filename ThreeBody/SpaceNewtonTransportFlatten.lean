module

public import ThreeBody.SpaceNewtonTransportBox

/-! # Coordinate identities for simultaneous position, velocity and parameter variations. -/
@[expose] public section
noncomputable section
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

lemma flat_sub (q v q' v' : Triple3) (μ μ' : E) (i : Axis) :
    flat (q-q') (v-v') (μ-μ') i = flat q v μ i - flat q' v' μ' i := by
  rcases i with ⟨a,b⟩
  fin_cases a <;> rfl

lemma flat_smul (r : ℝ) (q v : Triple3) (μ : E) (i : Axis) :
    flat (r • q) (r • v) (r • μ) i = r * flat q v μ i := by
  rcases i with ⟨a,b⟩
  fin_cases a <;> rfl

lemma flat_sum (q v : ι → Triple3) (p : ι → E) (i : Axis) :
    flat (∑ j, q j) (∑ j, v j) (∑ j, p j) i = ∑ j, flat (q j) (v j) (p j) i := by
  let f : (Triple3 × Triple3 × E) →ₗ[ℝ] ℝ :=
    { toFun := fun x => flat x.1 x.2.1 x.2.2 i
      map_add' := by
        intro x y
        rcases i with ⟨a,b⟩
        fin_cases a <;> rfl
      map_smul' := fun r x => flat_smul r _ _ _ _ }
  have h := map_sum f (fun j => (q j,v j,p j)) Finset.univ
  change flat _ _ _ i = _ at h
  simpa only [Prod.fst_sum,Prod.snd_sum,f,LinearMap.coe_mk,AddHom.coe_mk] using h

lemma flat_inj {q v q' v' : Triple3} {μ μ' : E} (h : flat q v μ = flat q' v' μ') :
    q = q' ∧ v = v' ∧ μ = μ' := by
  have r (i : Fin 7) : rows q v μ i = rows q' v' μ' i := by
    ext j
    exact congrFun h (i,j)
  exact ⟨Prod.ext (r 0) (Prod.ext (r 1) (r 2)),
    Prod.ext (r 3) (Prod.ext (r 4) (r 5)),r 6⟩

lemma combine (q v : Axis → Triple3) (p : Axis → E) (ξ : Axis → ℝ) (i : Axis) :
    flat (∑ j, ξ j • q j) (∑ j, ξ j • v j) (∑ j, ξ j • p j) i =
      ∑ j, ξ j * flat (q j) (v j) (p j) i := by
  rw [flat_sum]
  exact Finset.sum_congr rfl fun j _ => flat_smul _ _ _ _ i

lemma assemble {q v : Axis → Triple3} {p : Axis → E}
    (h : ∀ j i, flat (q j) (v j) (p j) i = if i = j then 1 else 0)
    (Q V : Triple3) (μ : E) :
    (∑ j, flat Q V μ j • q j) = Q ∧ (∑ j, flat Q V μ j • v j) = V ∧
      (∑ j, flat Q V μ j • p j) = μ := by
  apply flat_inj
  funext i
  rw [combine]
  simp [h]

end Transport

end Newton

end ThreeBody.Space
