module

public import LineBasis.Quadratic

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam
open LineGuard EqualStep


variable {m : Label→ℝ} {u v l a β δ t p g : ℝ}

abbrev Profile := ℝ × ℝ × ℝ × ℝ

def profile (a β δ t p g : ℝ) : Profile :=
  (t/δ,a/(β*δ),p/δ,(g/(β*δ))^2)

lemma at_most_four (s : 2<u) (r : u<v) (k : ∀ i,0<m i) (h : Balanced m u v l)
    (y : ℝ) :
    ∃ B : Finset Profile,B.card≤4 ∧ ∀ a β δ t p g,Family m u v l a β δ t p g →
      4*β^2=1 → t/δ=y → angle m u v y≠0 → profile a β δ t p g∈B := by
  by_cases b : admits m u v y ∧ angle m u v y≠0
  · let A:=mode l s r b.2
    have f : A.Fit:=mode_fit s r b.2 h b.1
    have l₀ : 0<A.code 13 := h.positive k s r
    obtain ⟨R,i,j⟩:=LineSpan.four A.code l₀ (Axes.last_positive f k)
    let φ (x : ℝ) : Profile:=(y,x,LineSpan.slope A.code x,LineSpan.width A.code x)
    refine ⟨R.image φ,Finset.card_image_le.trans i,?_⟩
    rintro a β δ t p g z e d _
    have hδ:=unit_spoke s r (k 3) h z e
    have al:=belongs s r h z e hδ (show angle m u v (t/δ)≠0 by rw [d];exact b.2)
    have c : LineSpan.Accepts A.code (a/(β*δ)) (p/δ) ((g/(β*δ))^2) := by
      unfold A
      generalize_proofs H at al
      exact (by simpa only [←d] using al)
    obtain ⟨i₁,i₂,i₃⟩:=j _ _ _ c
    exact Finset.mem_image.mpr ⟨_,i₁,by simp only [φ,profile,i₂,i₃,d]⟩
  refine ⟨∅,by simp,?_⟩
  rintro a β δ t p g z e rfl n
  exact False.elim (b ⟨first_mode z h e (unit_spoke s r (k 3) h z e),n⟩)

/-- The nonzero second-moment case gives at most eight profiles for
fixed masses and fixed ordered velocity shape, independently of scale. -/
theorem eight (s : 2<u) (r : u<v) (k : ∀ i,0<m i) (h : Balanced m u v l) :
    ∃ B : Finset Profile,B.card≤8 ∧ ∀ a β δ t p g,Family m u v l a β δ t p g →
      4*β^2=1 → angle m u v (t/δ)≠0 → δ≠0 ∧ profile a β δ t p g∈B := by
  obtain ⟨S,n,f⟩:=two_directions s r (k 3)
  choose b h₁ h₂ using at_most_four s r k h
  refine ⟨S.biUnion b,?_,?_⟩
  · calc
      _ ≤ ∑ y∈S,(b y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y∈S,4 := Finset.sum_le_sum (fun i _=>h₁ i)
      _ = S.card*4 := by simp
      _ ≤ 8 := Nat.mul_le_mul_right 4 n
  intro a β δ t p g z e j
  have d:=unit_spoke s r (k 3) h z e
  exact ⟨d,Finset.mem_biUnion.mpr ⟨_,f _ (first_mode z h e d),h₂ _ _ _ _ _ _ _ z e rfl j⟩⟩

end LineBasis
