import RulerCoupled

/-! A variation fixing positions on a rotating line must add the same scalar times position to each relative velocity. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {D Z : E → E}


variable [LinearOrder E] [IsStrictOrderedRing E] {q v u : Idx → E}
  {a b c t : E}

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma locked (k : x q≠0) (d : Law Z) (j : Z ∘ q=0) (g : y q=t • x q)
    (f : y v=t • x v) : y (Z ∘ v)=t • x (Z ∘ v) := by
  have e : Z ∘ x q=0 := funext fun i => congrFun j (Sum.inl i)
  have h : Z ∘ y q=0 := funext fun i => congrFun j (Sum.inr i)
  rw [g,dif_smul d,e,smul_zero,add_zero] at h
  have l := (smul_eq_zero.mp h).resolve_right k
  change Z ∘ y v=t • (Z ∘ x v)
  rw [f,dif_const_smul d l]

lemma uniform (k : x q≠0) (p : 0<a) (j : 0<b) (l : 0<c)
    (g : y q=t • x q) (n : y u=t • x u) (z : rot a b c q u=0) :
    ∃ s : E, u=s • q := by
  have θ : 0<a+b*t^2+c*(1+t)^2 :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg p (mul_nonneg j.le (_root_.sq_nonneg _)))
      (mul_nonneg l.le (_root_.sq_nonneg _))
  rw [scaled a b c t g n] at z
  obtain ⟨s,w⟩ := Symmetry.Gram.Coordinates.proportional
    ((smul_eq_zero.mp z).resolve_left θ.ne') (Umbilic.pos k).ne'
  refine ⟨s,?_⟩
  have v : y u=s • y q := by rw [g,n,w,smul_comm]
  funext i
  rcases i with i|i
  · exact congrFun w i
  exact congrFun v i

theorem At.immobile (w : At m h ℓ S φ) (a : S.Nonempty) (d : Law Z)
    (u : Fibre.Fixes φ Z) (k : ¬∀ i, Z (φ (velocity i))=0)
    (g : y (φ ∘ position)=t • x (φ ∘ position)) :
    y (φ ∘ velocity)≠t • x (φ ∘ velocity) := by
  intro f
  have n := w.point a
  have e : Z ∘ φ ∘ position=0 := funext ((Fibre.fixes_iff d).mp u).2
  have z := locked n d e g f
  obtain ⟨b,i⟩ := uniform n
    (Jacobi.positive (φ.comp sc) (mul_pos m.h₁ m.h₂))
    (Jacobi.positive (φ.comp sc) (mul_pos m.h₂ m.h₃))
    (Jacobi.positive (φ.comp sc) (mul_pos m.h₁ m.h₃))
    g z (w.constant d u)
  exact w.radial a d u k b i

end
end Three.Ruler
