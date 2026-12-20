import LineOrderSigns

/-! Use positivity to select two neighboring gaps and the long gap -/
namespace Three.LineOrder
noncomputable section
open RealPhase RealPhase.Fibre Umbilic Collinear LineReal LineFlex ComplexConjugate
variable {E : Type} [Field E] {c : ℝ →+* E} {a w : ℂ} {g : Mix E} {f : Mix ℝ} {σ : Edge → ℝ} {x y u v : E} {F : E → E} {m : Data} {h : ℝ}


structure Route (f : Mix ℝ) (σ : Edge → ℝ) (E : Type) [Field E] (i j k : I) : Prop where
  distinct : i ≠ j
  ordered : normal f σ k = normal f σ i + normal f σ j
  perm : ∀ b : I → E, Umbilic.total b = b i + b j + b k

lemma arrange [LinearOrder E] [IsStrictOrderedRing E] (s : Signed σ)
    (pos : ∀ i, 0 < gap c x y (normal f σ i)) : ∃ i j k, Route f σ E i j k := by
  have h := relation s f
  rcases s.2 .y with i|i <;> rcases s.2 .z with j|j <;>
    simp only [i,j,Complex.ofReal_one,Complex.ofReal_neg,one_mul,neg_mul] at h
  · exact ⟨0,1,2,by decide,h.symm,fun _ => rfl⟩
  · have b := congrArg (gap c x y) h
    have z : gap c x y (normal f σ 0) + gap c x y (normal f σ 1) =
        -gap c x y (normal f σ 2) := by
      simp only [gap,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
        map_add,map_neg] at b ⊢
      linear_combination b
    exact False.elim ((add_pos (pos 0) (pos 1)).not_ge (z.trans_le (neg_nonpos.mpr (pos 2).le)))
  · exact ⟨1,2,0,by decide,by linear_combination h,fun b => by unfold Umbilic.total;ring⟩
  exact ⟨0,2,1,by decide,by linear_combination -h,fun b => by unfold Umbilic.total;ring⟩

end
end Three.LineOrder
