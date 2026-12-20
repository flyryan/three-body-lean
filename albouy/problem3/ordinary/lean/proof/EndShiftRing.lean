import EndShiftReverse

/-! Polynomial expressions at positive time multiples respect this pairing. -/
namespace Three.EndShift
noncomputable section
open RealPhase RealPhase.Data Sampled MvPolynomial Filter Topology Set LogShear Real
variable {n : ℕ} {I J : Set ℝ} {p v q w : ℝ → Triple} {s t b σ : ℝ} {m : Data} {c : Fin n → ℝ} {f g u h : ℝ → ℝ} {r z : Snapshot}

lemma pair.add (a : pair b f g) (w : pair b u h) :
    pair b (fun t => f t+u t) (fun t => g t+h t) := by
  obtain ⟨F,j,k⟩ := a
  obtain ⟨G,l,y⟩ := w
  refine ⟨fun r t => F r t+G r t,j.add l,?_⟩
  filter_upwards [k,y] with t z r
  rw [z.1,z.2,r.1,r.2]
  exact ⟨rfl,rfl⟩

lemma pair.mul (a : pair b f g) (w : pair b u h) :
    pair b (fun t => f t*u t) (fun t => g t*h t) := by
  obtain ⟨F,j,k⟩ := a
  obtain ⟨G,l,y⟩ := w
  refine ⟨fun r t => F r t*G r t,j.mul l,?_⟩
  filter_upwards [k,y] with t z r
  rw [z.1,z.2,r.1,r.2]
  exact ⟨rfl,rfl⟩

lemma pair.clock (a : pair b f g) {d : ℝ} (p : 0<d) :
    pair b (fun t => f (d*t)) (fun t => g (d*t)) := by
  obtain ⟨F,j,k⟩ := a
  refine ⟨fun s t => F s (d*t),represented.clock (F:=F) j d p,?_⟩
  exact (tendsto_id.const_mul_atTop p).eventually k

theorem letters {ι : Type} {X Y : ℝ → ι → ℝ}
    (a : ∀ i, pair b (fun t => X t i) (fun t => Y t i)) (P : MvPolynomial ι ℝ) :
    pair b (fun t => eval (X t) P) (fun t => eval (Y t) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp only [eval_C]; exact pair.const _ _
  | add _ _ i j => simp only [map_add]; exact i.add j
  | mul_X _ k i => simp only [map_mul,eval_X]; exact i.mul (a k)

end
end Three.EndShift
