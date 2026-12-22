import IncidenceSection

/-! A nontrivial prime subideal of the normal ideal would lift to a nontrivial prime below the position ideal. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {K : Ideal Normals} {E : Type} [Field E] {c : ℝ →+* E} {N A B : V E}


lemma Free.pullback (d : Free K c N A B) (h : factor N A B≠0) :
    (RingHom.ker (project c N A B)).comap atArea=K := by
  have t : (RingHom.ker (project c N A B)).comap atArea=
      RingHom.ker ((project c N A B).comp atArea) := by ext f; rfl
  rw [t,projected c h,d.kernel]

lemma Case.no_smaller (w : Case m h S) (d : K.IsPrime) (i : K ≤ ideal S)
    (g : F∈K) (v : atArea F≠0) : K=ideal S := by
  apply free d
  intro E _ c N A B a
  obtain ⟨r,k,n⟩ := w.tri
  have h := (a.point i k n).1
  have b := a.pullback h
  have e : atArea F∈RingHom.ker (project c N A B) := by
    rw [←b] at g
    exact g
  let _ := RingHom.ker_isPrime (project c N A B)
  have u := Tilt.pos_prime w.shell w.prime
  have y : RingHom.ker (project c N A B)=positionEquations S := by
    by_contra m
    have l := Ideal.height_add_one_le_of_lt_of_isPrime
      (lt_of_le_of_ne (a.below i w) m)
    rw [w.d] at l
    have f : (RingHom.ker (project c N A B)).height≤0 :=
      (ENat.add_le_add_iff_right (by simp)).mp (le_trans l (by rw [zero_add]))
    rw [Ideal.height_eq_zero_iff_eq_bot.mp (le_antisymm f bot_le),Ideal.mem_bot] at e
    exact v e
  rw [y] at b
  exact b.symm

end
end Three.Incidence
