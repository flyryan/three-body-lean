import ApsisViewClosed

/-! On a Kepler frame the preservation question reduces to saturation in the apsidal reading. -/
namespace Three.ApsisView
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot}


def readings (k : ℝ) (H : V ℝ) (T : Set Snapshot) := read k H '' T
def saturated (k : ℝ) (H : V ℝ) (S T : Set Snapshot) :=
  ∀ r∈S,read k H r∈readings k H T → r∈T

theorem preserved (f : Frame m k H a B S) (i : T⊆S) (z : saturated k H S T) :
    m.Persists T := by
  intro I p v c x y d e j
  have g:=(f.complete _ (i j) _).mp (contains_arc c d (holds e))
  exact z _ g.1 ⟨_,j,g.2.symm⟩

theorem criterion (f : Frame m k H a B S) (i : T⊆S) (p : LineComplete.sliced m T) :
    m.Persists T ↔ saturated k H S T := by
  refine ⟨?_,preserved f i⟩
  rintro u r g ⟨b,y,v⟩
  exact PhaseCompass.includes_hull p u (f.physical _ (i y)) y
    ((f.complete _ (i y) r).mpr ⟨g,v.symm⟩)

lemma perpendicular (f : Frame m k H a B S) (i : T⊆S) (d : A∈readings k H T) :
    H ⋆₃ A=0 := by
  obtain ⟨r,h,rfl⟩:=d
  exact (recover f (i h)).2.1

lemma admitted (f : Frame m k H a B S) (A : V ℝ) :
    ∃ N,ApsisSheet.unit H N ∧ 0<denom k A N := by
  obtain ⟨N,u,g⟩:=PhaseOrbitBase.unit_perp H
  have p:=f.attractive
  rcases le_or_gt 0 (N ⋆₃ A) with b|b
  · exact ⟨N,⟨u,g⟩,add_pos_of_pos_of_nonneg p b⟩
  refine ⟨(-1:ℝ) • N,⟨?_,?_⟩,?_⟩
  · rw [mul_dot,dot_mul,u];norm_num
  · rw [dot_mul,g,mul_zero]
  rw [denom,mul_dot];linarith

theorem all (f : Frame m k H a B S) (v : H ⋆₃ A=0) : A∈readings k H S := by
  obtain ⟨N,u,g⟩:=admitted f A
  exact ⟨_,member f u g.ne',(measured f v u g.ne').trans (ite_eq_left g)⟩

end
end Three.ApsisView
