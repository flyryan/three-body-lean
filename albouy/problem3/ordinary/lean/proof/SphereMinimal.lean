import CollinearFinal

/-! With two free velocities, the generic prime is minimal over the position, angular momentum and energy equations. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}


lemma minimal {P J : Ideal Phase} (k : P.height=(projection P).height+4)
    (p : P.IsPrime) (q : J.IsPrime) (s : J≤P) (l : m.joint h ℓ≤J)
    (a : ∃ i, normalXY i∉P) (v : projection P≤projection J) : P=J := by
  have g : 4≤J.height := (m.shell_count h ℓ).symm.le.trans (Ideal.height_mono l)
  let d := J.height-4
  have z : d+4=J.height := tsub_add_cancel_of_le g
  have b : J.height≤d+1+1+1+1 := by
    rw [←z,show (4:ℕ∞)=1+1+1+1 by norm_num,←add_assoc,←add_assoc,←add_assoc]
  obtain ⟨i,n⟩ := a
  have t := Tilt.joint q b l ⟨i,fun e => n (s e)⟩
  have u : P.height≤J.height :=
    k.le.trans ((add_le_add_left ((Ideal.height_mono v).trans t) 4).trans z.le)
  rcases s.eq_or_lt with i|i
  · exact i.symm
  have r := Ideal.height_add_one_le_of_lt_of_isPrime i
  have t' := (show (projection P).IsPrime from Ideal.comap_isPrime _ _)
  have b' : P.height≠⊤ := by rw [k];simp [Ideal.height_ne_top t'.ne_top]
  exact False.elim (lt_irrefl _ ((ENat.add_one_le_iff b').mp
    ((add_le_add_left u 1).trans r)))

end
end Three.Sphere
