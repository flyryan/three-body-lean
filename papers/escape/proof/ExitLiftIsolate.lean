import ExitLiftColumn

/-! Choose the first force by its unique center, allowing any repeated pair of others. -/
namespace Three.ExitLift
noncomputable section
open RealPhase ZPlane LogPole LinePole ExitPulse ExitForce ExitRate ExitPlane 
variable {E : Type} [Field E] [CharZero E] {s x y z : E} {D W : E → E} {k : ℝ →+* E}
  {r P Q : Edge → E} {a b c u w : Edge → ℝ} {F G : Edge → Edge → ℝ}


lemma isolated (h : Clock k D s) (p : Roots k s r a b)
    (f : D (D x)=terms k s r u w) (g : ∀ i,u i≠0)
    (d : ∃ i,∀ j,i≠j→a i≠a j) : ¬rigid D s x := by
  have work (i j l : Edge) (b₁ : a i≠a j) (b₂ : a i≠a l)
      (e : D (D x)=term s (r i) (k (u i)) (k (w i)) +
       term s (r j) (k (u j)) (k (w j)) + term s (r l) (k (u l)) (k (w l))) :
      ¬rigid D s x := by
    have z : Forces k D s (r i) (r j) (r l) x (a i) (b i) (a j) (b j)
        (a l) (b l) (u i) (w i) (u j) (w j) (u l) (w l) :=
      ⟨p.height i,.inl b₁,.inl b₂,g i,⟨p.live i,p.live j,p.live l⟩,p.square i,
        p.square j,p.square l,e⟩
    obtain ⟨T,l₀,T₀,t₀,y⟩:=z.free h.law h.step h.real
    exact fun q=>one_ne_zero (y.symm.trans (q T ⟨l₀,T₀,t₀⟩))
  obtain ⟨i,hi⟩:=d
  unfold terms at f
  cases i
  · exact work .x .y .z (hi _ (by decide)) (hi _ (by decide)) f
  · exact work .y .x .z (hi _ (by decide)) (hi _ (by decide)) (by rw [f];ac_rfl)
  exact work .z .x .y (hi _ (by decide)) (hi _ (by decide)) (by rw [f];ac_rfl)

theorem moved (h : Clock k D s) (p : Roots k s r a b)
    (f : projected k D s r P F G) (d : ∃ i,∀ j,i≠j→a i≠a j)
    (g : ∀ i,mix c F i ≠ 0) : ¬rigid D s (read k c P) :=
  isolated h p (joined h f c) g d

end
end Three.ExitLift
