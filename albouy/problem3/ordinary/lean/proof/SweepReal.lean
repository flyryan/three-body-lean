import SweepRank

/-! A genuine motion of a real component provides an anchor
for the infinitesimal rotation test. -/
namespace Three.RealPhase.Data.Spin
noncomputable section
open Symmetry
variable {m : Data} {ω ℓ : V ℝ} {D : Phase → Phase} {P : Ideal Phase}
  {h : ℝ} {S : Set Snapshot} {x : V Phase} (a : m.Spin ω D)
include a

lemma anchor (w : ¬Maintains D (equationsOf S)) :
    ∃ x∈columns, ((sc ∘ ω) ×₃ x) ⋆₃ ((sc ∘ ω) ×₃ x)∉equationsOf S := by
  by_contra! b
  apply w
  intro f _
  rintro _ ⟨r,k,rfl⟩
  let φ := observe (relative r)
  apply by_columns (φ:=φ) (a.change.law.post φ)
    (fun t => by rw [Function.comp_apply,a.const,map_zero]) _ f
  intro y t
  have n := b y t _ (Set.mem_image_of_mem _ k)
  rw [map_dot] at n
  change φ ∘ (D ∘ y)=0
  rw [a.turns _ t]
  exact Classical.byContradiction fun z => (norm_positive z).ne' n

lemma sweep (e : ω ×₃ ℓ=0) (b : m.joint h ℓ≤equationsOf S)
    (w : ¬Maintains D (equationsOf S)) : m.Sweep h ℓ D (equationsOf S) := by
  obtain ⟨x,u,n⟩ := a.anchor w
  exact ⟨a.change,a.level e b,fun _ _ v => a.transverse u (fun k => n (v k))⟩

theorem rigid (s : S ⊆ m.shell h ℓ) (e : ω ×₃ ℓ=0) (u : m.Persists S)
    (p : (cartEquations S).IsPrime) (t : (cartEquations S).height=6)
    (z : ℓ≠0 ∨ ¬positionRelation S) : Maintains D (equationsOf S) := by
  by_contra w
  have v : ∀ r∈S, m.Valid r := fun _ k => (s k).1
  have q := (same_prime s).mp p
  rw [cartesian_count v] at t
  have k := a.sweep e (level_below s) w
  obtain ⟨l,y,_⟩ := k.consequence q t (invariant_set v u) w
  exact z.elim (fun b => b l) (fun n => n ((horizontal_iff v q).mp
    (fun b => y (fun r j h => b r j (core_le _ _ h)))))

end
end Three.RealPhase.Data.Spin
