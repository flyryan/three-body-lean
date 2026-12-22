import RayRowsPhysical

/-! Only finitely many ordered limiting ratios survive the first test at nonzero transverse displacement. -/
namespace Three.RayRows
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RaySeed
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {E : ℝ} {l : V ℝ}

theorem finite (m : Data) :
    ∃ S : Finset ℝ, ∀ {r : Snapshot} {E : ℝ} {ℓ n : V ℝ} {g d : ℝ} {v b : Point}
      {H : Track} {e : V ℝ} {x y : ℝ}, Thin m r E ℓ n → Scales m g d 1 →
      Sol m g v b H → ready m r n g d v b H →
      Ordered v e x y → Irregular m x y → escapes e b → x/y ∈ S := by
  obtain ⟨S,u⟩:=StraightRows.finite m.h₁ m.h₂ m.h₃
  refine ⟨S,?_⟩
  rintro r E ℓ n g d v b H e x y h k p z w f ⟨l,j,a⟩
  exact u _ _ _ _ w.left w.right a (rows h k p z w f j a)

theorem spin (th : Thin m r E ℓ n) (sc : Scales m g d 1)
    (p : Sol m g v b H) (k : ready m r n g d v b H)
    (w : Ordered v e x y) (irr : Irregular m x y) (j : l ⋆₃ e=0) (u : active l b) :
    RayMass.B m x y * RayFrame.pos l b .x + RayMass.A m x y * RayFrame.pos l b .y ≠ 0 := by
  obtain ⟨a,b⟩:=RayMass.positive m w.left w.right
  exact StraightRows.spin a b w.left w.right (rows th sc p k w irr j u) u

end
end Three.RayRows
