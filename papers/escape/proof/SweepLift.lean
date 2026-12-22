import SweepLocus

/-! Every rotation compatible with the prescribed angular momentum
either preserves the ideal or produces a physical five-constraint family
with only a projective condition on its plane. -/
namespace Three.RealPhase.Data.Spin
noncomputable section
open Symmetry
variable {m : Data} {ω ℓ : V ℝ} {D : Phase → Phase} {h : ℝ} {S : Set Snapshot}
  (a : m.Spin ω D)
include a

theorem lift (s : S ⊆ m.shell h ℓ) (e : ω ×₃ ℓ=0) (u : m.Persists S)
    (p : (cartEquations S).IsPrime) (t : (cartEquations S).height=6)
    (w : ¬Maintains D (equationsOf S)) :
    ℓ=0 ∧ ∃ T, S ⊆ T ∧ T ⊆ m.shell h ℓ ∧ m.Persists T ∧
      (cartEquations T).IsPrime ∧ (cartEquations T).height=5 ∧
      equationsOf T=core a.change.law (equationsOf S) ∧ planeRelation T := by
  have g : ∀ r∈S, m.Valid r := fun _ k => (s k).1
  have q := (same_prime s).mp p
  rw [cartesian_count g] at t
  have k := a.sweep e (level_below s) w
  obtain ⟨l,_,v⟩ := k.consequence q t (invariant_set g u) w
  obtain ⟨T,i,j,b,x⟩ := larger s a.change.law a.const k.level v
  have d : (cartEquations T).IsPrime :=
    (same_prime j).mpr (by rw [x];exact core_prime sc _ q)
  have y : (cartEquations T).height=5 := by
    rw [cartesian_count (m:=m) (fun _ r => (j r).1),x]
    exact k.count q t w
  exact ⟨l,T,i,j,b,d,y,x,(fifth_necessary j d y b).2.2⟩

theorem rigid_plane (s : S ⊆ m.shell h ℓ) (e : ω ×₃ ℓ=0) (u : m.Persists S)
    (p : (cartEquations S).IsPrime) (t : (cartEquations S).height=6)
    (z : ℓ≠0 ∨ ¬planeRelation S) : Maintains D (equationsOf S) := by
  by_contra w
  obtain ⟨k,T,i,_,_,_,_,_,b⟩ := a.lift s e u p t w
  exact z.elim (fun l => l k) (fun l => l (plane_sub i b))

theorem envelope (s : S ⊆ m.shell h ℓ) (e : ω ×₃ ℓ=0) (u : m.Persists S)
    (p : (cartEquations S).IsPrime) (t : (cartEquations S).height=6)
    (b : planeRelation S) :
    ∃ T, S ⊆ T ∧ (∀ r∈T, m.Valid r) ∧ (equationsOf T).IsPrime ∧
      Maintains D (equationsOf T) ∧ planeRelation T := by
  by_cases w : Maintains D (equationsOf S)
  · exact ⟨S,Set.Subset.refl _,fun _ r => (s r).1,(same_prime s).mp p,w,b⟩
  obtain ⟨_,T,i,j,_,q,_,k,v⟩ := a.lift s e u p t w
  exact ⟨T,i,fun _ r => (j r).1,(same_prime j).mp q,k.symm ▸ core_stable _ _,v⟩

end
end Three.RealPhase.Data.Spin
