import PoleRuleFinal

/-! A real residue can be added or transported along an eventual equality. -/
namespace Three.PolePair
noncomputable section
open Filter Topology RealPole PoleTerm PoleRule 
variable {a b c d h ℓ s t u v w x y p q r A B : ℝ} {f g : ℝ → ℝ} 


structure Read (h : ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop where
  proof : Test h f a

lemma Read.sum (k : Read h f a) (z : Read h g b) :
    Read h (fun s=>f s+g s) (a+b) := ⟨plus k.proof z.proof⟩

lemma Read.scale (k : Read h f a) (x : ℝ) :
    Read h (fun s=>x*f s) (x*a) := ⟨times x k.proof⟩

lemma Read.replace (k : Read h f a) (e : ∀ᶠ s in atTop, f s=g s) (u : a=b) :
    Read h g b := by
  subst b
  exact ⟨Test.congr k.proof e⟩

lemma Read.cancel (k : Read h f a) (e : OpenTest.primitive f) : a=0 :=
  Test.zero k.proof e

lemma pure (a b u : ℝ) {i : ℕ} (z : i=3 ∨ i=4) :
    Read a (fun s=>u * mono b i s) 0 := by
  rw [←mul_zero u]
  exact ⟨times u (PoleRule.diag a b z)⟩

end
end Three.PolePair
