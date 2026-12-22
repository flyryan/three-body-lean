import ChoosePlaneRatio

/-! No rational phase observable is a nonconstant first integral on any fixed plane at zero angular momentum. -/
namespace Three.ChoosePlane
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace ZeroPlane MvPolynomial
variable {m : Data} {h : ℝ} {r t : Snapshot} {n e d : V ℝ} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


variable {f g : Phase}

theorem with_exclusion (a : n ≠ 0) (v : g ∉ equationsOf (Curve.flat m h n)) :
    ∃ r, Physical m h n r ∧ observe (relative r) g ≠ 0 := by
  rw [←dense m h a] at v
  by_contra! z
  exact v (fun _ ⟨x,y,e⟩ => e ▸ z x y)

theorem constant (a : n ≠ 0) (v : g ∉ equationsOf (Curve.flat m h n))
    (b : LevelRatio.bracket m g f ∈ equationsOf (Curve.flat m h n)) :
    ∃ c : ℝ, f - sc c * g ∈ equationsOf (Curve.flat m h n) := by
  obtain ⟨r,p,y⟩ := with_exclusion a v
  have t := p.2.1.1.1
  rw [←hull p,Trace.equations t] at b ⊢
  refine ⟨observe (relative r) f / observe (relative r) g,propagate ?_ y ?_⟩
  · rwa [LevelRatio.subtract]
  rw [map_sub,map_mul,read_scalar t,div_mul_cancel₀ _ y,sub_self]

theorem equivalent (a : n ≠ 0) (v : g ∉ equationsOf (Curve.flat m h n)) :
    LevelRatio.bracket m g f ∈ equationsOf (Curve.flat m h n) ↔
      ∃ c : ℝ, f - sc c * g ∈ equationsOf (Curve.flat m h n) := by
  refine ⟨constant a v,?_⟩
  rintro ⟨c,b⟩
  have u := invariant_set (m:=m) (S:=Curve.flat m h n) (fun _ k => k.1.1)
    (Curve.flat_persists m h n)
  rw [←LevelRatio.subtract m g f c]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (u _ b)) (Ideal.mul_mem_left _ _ b)

theorem avoids_one (m : Data) (h : ℝ) (a : n ≠ 0) :
    ∃ r ∈ Curve.flat m h n, ¬ ∃ S ∈ FreeDirections.catalogue m h, r ∈ S := by
  obtain ⟨r,p⟩ := any_plane m h a
  exact ⟨r,p.2.1,avoids p.2.1.1 (sharp p)⟩

end
end Three.ChoosePlane
