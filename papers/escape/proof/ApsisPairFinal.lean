import ApsisPairCoordinates

/-! Separate any two rejected readings by a single polynomial, uniformly on ordinary states. -/
namespace Three.ApsisPair
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView ApsisImage PhaseLift MvPolynomial
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {F G C₁ C₂ : Snapshot→ℝ} {L₁ : V ℝ→ℝ}


lemma signs (k : ℝ) (H : V ℝ) (f : form L₁) (v : m.Valid r) (z : ordinaryZeros T r)
    (d : ∀ b∈T,m.Valid b) (h : ∀ b∈T,L₁ (ApsisView.read k H b)=0) :
    L₁ (ApsisView.read k H r)=0 ∨ L₁ (ApsisView.read (-k) H r)=0 := by
  obtain ⟨p,x⟩:=f
  obtain ⟨P,q,y⟩:=(value m k H p).test
  rw [←x,←x,←y r v]
  exact q.transfer z fun b j=>(y b (d b j)).mpr (Or.inl ((x _).trans (h b j)))

theorem either {E : Set (V ℝ)} (e : ApsisImage.closed E) (v : m.Valid r)
    (z : ordinaryZeros T r) (d : ∀ b∈T,m.Valid b) (h : readings k H T ⊆ E) :
    ApsisView.read k H r∈E ∨ ApsisView.read (-k) H r∈E := by
  by_cases n : ApsisView.read k H r∈E
  · exact Or.inl n
  have b : ∃ F,form F ∧ (∀ x∈E,F x=0) ∧ F (ApsisView.read k H r)≠0:=by
    by_contra! u
    exact n (e _ (fun F g y=>u F g y))
  obtain ⟨F,f,j,l⟩:=b
  refine Or.inr (e _ fun G g u=>?_)
  have a:=signs k H ((f.pow 2).add (g.pow 2)) v z d (by
    intro b i
    have c:=h (show ApsisView.read k H b∈readings k H T from ⟨b,i,rfl⟩)
    simp [j _ c,u _ c])
  rcases a with a|a
  · nlinarith [sq_pos_of_ne_zero l,sq_nonneg (G (ApsisView.read k H r))]
  nlinarith [sq_nonneg (F (ApsisView.read (-k) H r))]

end
end Three.ApsisPair
