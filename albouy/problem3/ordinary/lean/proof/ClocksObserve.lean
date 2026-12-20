import ClocksSplit

/-! Read the remaining identity as a polynomial observable on the first state. -/
namespace Three.Clocks
noncomputable section
open RealPhase RealPhase.Data Sampled MvPolynomial Filter Topology Set
variable {n : ℕ} {I : Set ℝ} {p v : ℝ → Triple} {s t : ℝ} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}

theorem specify (z : Fin n → Snapshot) (t : ℝ) (k : m.Valid r) :
    (observe (relative r)).comp (hold t z)=point t (Fin.cons r z) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, hold, eval₂Hom_C, read_scalar k, point, eval_C]
  rintro (_|⟨i,j⟩)
  · rw [RingHom.comp_apply,hold,eval₂Hom_X',others,read_scalar k,point,eval_X]
    rfl
  rw [RingHom.comp_apply,hold,eval₂Hom_X',point,eval_X]
  cases i using Fin.cases with
  | zero => simp [others,mark]
  | succ u => simp [others,mark,read_scalar k]

def allValues (M : Set Snapshot) (f : Sampled.Poly n) : Prop :=
  ∀ t, ∀ z : Fin n → Snapshot, (∀ i, z i∈M) → point t z f=0

theorem combine {f : Sampled.Poly (n+1)} (u : S ⊆ m.shell h ℓ)
    (a : Patch.family S) (e : ∀ y∈S, allValues (m.shell h ℓ) (cut y f)) :
    allValues (m.shell h ℓ) f := by
  intro t z k
  let b := fun i : Fin n => z i.succ
  have g : Fin.cons (z 0) b = z := by
    funext i
    cases i using Fin.cases <;> simp [b]
  have d (y) (j : y∈S) : observe (relative y) (hold t b f)=0 := by
    rw [← RingHom.comp_apply,specify b t (u j).1,←shorten,RingHom.comp_apply]
    exact e y j t b (fun i => k i.succ)
  have w := Patch.propagate u a d _ (k 0)
  rwa [← RingHom.comp_apply,specify b t (k 0).1,g] at w

end
end Three.Clocks
