import FastGridAtoms
import FastGridTimes

/-! Reducing the Wronskian on independent slots to a comparison with the shorter schedule. -/
namespace Three.FastGrid
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data MvPolynomial
variable {m : Data} {n : ℕ} {b : Fin (n+1) → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {x : ℝ → Block n} {F G P Q : Code (n+1)} {l r d : ℝ}
open FastTerms


theorem Pair.split (h : Pair m b F P) (e : ∀ z ∈ S, m.Valid z) (u : Runs m S (Fin.tail b) I x) :
    Splits m S I x (b 0) F P := by
  induction h with
  | num a => exact number (y:=a) (fun _ _ _ _ => literal _ _)
  | zero => exact number (y:=0) (fun _ _ _ _ => nil _)
  | atom i z => exact variable_row e u i z
  | add _ _ p q =>
    obtain ⟨a,r,j,k⟩ := p
    obtain ⟨g,h,i,l⟩ := q
    exact ⟨_,_,.plus j i,fun z w t b => by
      simp only [Pi.add_apply,map_add,(k z w t b).1,(k z w t b).2,
        (l z w t b).1,(l z w t b).2,and_self]⟩
  | mul _ _ p q =>
    obtain ⟨a,r,j,k⟩ := p
    obtain ⟨g,h,i,l⟩ := q
    exact ⟨_,_,times j i,fun z w t b => by
      simp only [Pi.add_apply,Pi.mul_apply,map_mul,map_add,(k z w t b).1,(k z w t b).2,
        (l z w t b).1,(l z w t b).2,and_self]⟩

def drift {n : ℕ} (S : Set Snapshot) (d : ℝ) (F G P Q : Code n) :=
  ∀ r, On S r → value r P * value r G - value r F * value r Q = d * value r G ^ 2

theorem compare (B : FastFlow.Window m S) (e : ∀ z ∈ S, m.Valid z)
    (w : b 0 ≠ 0) (h : Pair m b F P) (k : Pair m b G Q)
    (i : drift S d F G P Q) (o : l < r)
    (u : Runs m S (Fin.tail b) (Ioo l r) x) (y : Full S (Ioo l r) x) :
    ∀ z ∈ S, ∀ t ∈ Ioo l r, ∀ s ∈ Ioo l r,
      value (Fin.cons z (x t)) F * value (Fin.cons z (x s)) G =
      value (Fin.cons z (x t)) G * value (Fin.cons z (x s)) F := by
  obtain ⟨f,p,f₁,f₂⟩ := h.split e u
  obtain ⟨g,q,g₁,g₂⟩ := k.split e u
  have v : Identity S (Ioo l r) d f g p q := by
    rintro _ ⟨z,hz,rfl⟩ t ht
    rw [(f₂ _ hz _ ht).1,(g₂ _ hz _ ht).1,(f₂ _ hz _ ht).2,(g₂ _ hz _ ht).2]
    apply i
    intro j
    cases j using Fin.cases with
    | zero => simpa using hz
    | succ j => simpa using u.stays t ht j
  intro z hz t ht s hs
  have z₀ := FastTerms.fixed B e o w f₁ g₁ v (span_analytic u isOpen_Ioo)
    (y.noAffine o u.stays) _ ⟨z,hz,rfl⟩ t ht s hs
  rw [(f₂ _ hz _ ht).1,(g₂ _ hz _ ht).1,(f₂ _ hz _ hs).1,(g₂ _ hz _ hs).1] at z₀
  exact z₀

end
end Three.FastGrid
