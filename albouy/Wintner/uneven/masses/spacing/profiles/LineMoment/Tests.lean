module

public import LineMoment.Extract

@[expose] public section
noncomputable section
namespace LineMoment
open Four
open scoped Matrix Classical
variable {u v p q : ℝ} {m X Y Z : Label → ℝ}
open Beam Strait
variable {d t a b : ℝ} {w : Label→ℝ}

/-- Turning the four moment equations into tests against any cubic which is
presented as two chosen linear terms and one affine term. -/
lemma four {L : Grid Label} (h : Plot X Y L) (k : Lower m X Y L 4) : tests m X Y := by
  intro t α β s t'
  let Z₀ := (Polynomial.X : Polynomial ℝ)-Polynomial.C t
  let f := (Z₀-Polynomial.C α)*(Z₀-Polynomial.C β)*
    (Polynomial.C s+Polynomial.C t'*Z₀)
  have e (r : ℝ) : f.eval r=sample t α β s t' r := by
    simp [sample,tilt,f,Z₀]
  have a : Z₀.natDegree≤1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have l (u : ℝ) : (Z₀-Polynomial.C u).natDegree≤1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le a (by simp))
  have b : (Polynomial.C s+Polynomial.C t'*Z₀).natDegree≤1 :=
    Polynomial.natDegree_add_le_of_degree_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans a)
  have c : f.natDegree≤3 :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (l α) (l β))) b)
  have z:=all_lower (k:=3) k f c
  simp only [e] at z
  exact h.xGood.join h.yGood z h.free

lemma tests.permute (h : tests m X Y) (σ : Equiv.Perm Label) :
    tests (m ∘ σ) (X ∘ σ) (Y ∘ σ) := by
  intro t α β s t'
  obtain ⟨a,b,l⟩:=h t α β s t'
  have z (i) : response (m ∘ σ) (X ∘ σ) (Y ∘ σ) (sample t α β s t') i =
      response m X Y (sample t α β s t') (σ i) :=
    Equiv.sum_comp σ (fun j => pull m X (σ i) j*sample t α β s t' (rel X Y (σ i) j))
  refine ⟨a,b,fun i j=>?_⟩
  rw [z,z]
  exact l _ _

lemma outside {L : Grid Label} (h : Plot X Y L) (σ : Equiv.Perm Label) :
    notLine (X ∘ σ) (Y ∘ σ) := by
  rintro ⟨a,p⟩
  have d (i j) : Y i-Y j=a*(X i-X j) := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using p (σ.symm i) (σ.symm j)
  apply h.free
  rw [area,d,d]
  ring

theorem reflection {L : Grid Label} (h : Plot X Y L) (k : Lower m X Y L 4)
    (hm : ∀ i,0<m i) (σ : Equiv.Perm Label) (s : StrictMono (X ∘ σ)) :
    X (σ 3)-X (σ 2)=X (σ 1)-X (σ 0) ∧ Y (σ 3)-Y (σ 2)=Y (σ 1)-Y (σ 0) ∧
      m (σ 0)=m (σ 3) ∧ m (σ 1)=m (σ 2) :=
  sorted (fun i=>hm (σ i)) s (outside h σ) ((four h k).permute σ)

end LineMoment
