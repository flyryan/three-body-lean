import RadialCount
import RadialMove

/-! Apply the count to ordinary polynomial measurements in phase
space. The chart also contains the three physical distance roots. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial MvPolynomial

def Ordinary {ι : Type} (v : ι → Phase) := ∀ i, v i∈cartIn.range

variable {ι : Type} {P : Ideal Phase} {v : ι → Phase} {f : Phase}
  {S : Set Snapshot} {m : Data} {h : ℝ} {ℓ : V ℝ}

lemma Ordinary.more (w : Ordinary v) (x : f∈cartIn.range) : Ordinary (cons f v) := by
  rintro (_|i)
  · exact x
  exact w i

lemma ordinary_real (t) : sc t∈cartIn.range := ⟨C t,cart_c t⟩
lemma xcol : Ordinary Xcol := fun i => ⟨X (.inr (.inl i)),cart_q _⟩
lemma ycol : Ordinary Ycol := fun i => ⟨X (.inr (.inr i)),cart_q _⟩
lemma ucol : Ordinary (edgeV .x) := fun i => ⟨X (.inl (.inl i)),cart_v _⟩
lemma wcol : Ordinary (edgeV .y) := fun i => ⟨X (.inl (.inr i)),cart_v _⟩
lemma Ordinary.dot {x y : V Phase} (u : Ordinary x) (w : Ordinary y) :
    x ⋆₃ y∈cartIn.range :=
  cartIn.range.add_mem (cartIn.range.add_mem (cartIn.range.mul_mem (u _) (w _))
    (cartIn.range.mul_mem (u _) (w _))) (cartIn.range.mul_mem (u _) (w _))
lemma Ordinary.read {x : V Phase} (u : Ordinary x) (a : V ℝ) :
    Frame.dot a x∈cartIn.range :=
  Ordinary.dot (x:=sc ∘ a) (fun _ => ordinary_real _) u

lemma ordinary_count [Fintype ι] (p : P.IsPrime) (a : Three.Radial.Free sc P v) (w : Ordinary v)
    (n : ℕ) (z : 12≤Fintype.card ι+n) : P.height≤↑n := by
  choose u e using w
  have eq : cartIn.comp (eval₂Hom C u)=eval₂Hom sc v := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,eval₂Hom_C,cart_c,eval₂Hom_C]
    intro i
    rw [RingHom.comp_apply,eval₂Hom_X',eval₂Hom_X',e]
  have b : Three.Radial.Free C (P.comap cartIn) u := by
    intro g k
    apply a
    rw [←eq]
    exact k
  have t : Fintype.card (Idx ⊕ Idx)=12 := by simp [Idx]
  rw [←cart_height]
  exact Three.Radial.bound n (Ideal.comap_isPrime _ _) b (t.le.trans z)

theorem seven [Fintype ι] (p : P.IsPrime) (k : 6≤P.height) (w : Ordinary v)
    (n : 7≤Fintype.card ι) (a : Three.Radial.Free sc P v) : False := by
  have g := k.trans (ordinary_count p a w 5 (by omega))
  norm_num at g

#print axioms seven
end
end Three.RealPhase.Data.Radial
