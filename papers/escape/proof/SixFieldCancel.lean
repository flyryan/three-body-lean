import SixFieldLinear

/-! A transcendental ratio splits a relation into two shorter relations. -/
namespace Three.SixField
noncomputable section
open Symmetry RealPhase RealPhase.Data
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}
  {t : Finset Power} {i j : Power} {u w : Power → ℝ}


lemma normalize (i : Power) (z : expression t u∈P) :
    expression t (fun j => u j / u i)∈P := by
  have q := P.mul_mem_left (sc (u i)⁻¹) z
  rw [scaled] at q
  simpa only [div_eq_mul_inv,mul_comm] using q

lemma lower (p : P.IsPrime) (height : P.height=6)
    (v : m.joint h ℓ≤P) (r : m.Invariant P) (b : ℓ≠0 ∨ Horizontal P)
    (z : expression t u∈P) (h₀ : u i≠0)
    (e : Transcendental (base m h ℓ) (u j / u i)) :
    ∃ c : Power → ℝ, c i=0 ∧ c j=1 ∧ expression t c∈P := by
  obtain ⟨δ,d,k⟩ := Parameter.choose _ e
  obtain ⟨D,a⟩ := lift d.law (m:=m) (h:=h) (ℓ:=ℓ) k
  refine ⟨δ ∘ (fun j => u j / u i),?_,d.one,?_⟩
  · exact show δ (u i / u i)=0 by rw [div_self h₀,d.law.one]
  rw [←even a]
  exact stable d a p height v r k b _ (normalize i z)

lemma split (z : expression t u∈P) (g : expression t w∈P)
    (l : i∈t) (k : j∈t) (x : w i=0) (y : w j=1)
    (ind : ∀ s ⊂ t, ∀ a, expression s a∈P → expression s a∈J) :
    expression t u∈J := by
  classical
  have a : expression t w∈J := by
    rw [←remove l x]
    exact ind _ (Finset.erase_ssubset l) w (by rwa [remove l x])
  let c := fun r => u r-u j*w r
  have e : c j=0 := by simp [c,y]
  have q : expression t c=expression t u-sc (u j)*expression t w := difference _ _ _ _
  have h : expression t c∈J := by
    rw [←remove k e]
    apply ind _ (Finset.erase_ssubset k)
    rw [remove k e,q]
    exact P.sub_mem z (P.mul_mem_left _ g)
  rw [q] at h
  exact (sub_add_cancel _ _ : expression t u-sc (u j)*expression t w+
    sc (u j)*expression t w=expression t u) ▸ J.add_mem h (J.mul_mem_left _ a)

end
end Three.SixField
