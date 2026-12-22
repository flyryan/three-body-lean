import IsoPencilIntersection

/-! The intersection contains a radial state at the launch placement, for every energy. -/
namespace Three.IsoPencil
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial LineLaunch IsoSample IsoDegrees
variable {m : Data} {h t u : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


theorem meets (a : m.m₁=m.m₂) (h : ℝ) : ∃ v,(start m h,v)∈core m h := by
  have y:=valid a h 0
  obtain ⟨v,c,e,u,s⟩:=Place.radial (q:=start m h) y.1 (Place.room (shell a h 0).2.1)
  have f : Axial.H .x v.pair=0 := by
    rw [s,show Axial.H .x (u • (start m h).pair)=u • Axial.H .x (start m h).pair
      from Axial.scale u .x true (start m h).pair,midpoint,smul_zero]
  have b : B .x (start m h).pair ×₃ B .x v.pair=0 := by
    rw [s,show B .x (u • (start m h).pair)=u • B .x (start m h).pair
      from Axial.scale u .x false (start m h).pair,cross_scaled,cross_self,smul_zero]
  exact ⟨v,⟨y.1,y.2.1,c⟩,e,(symmetry a h 0).dist (launch m h 0) (Set.mem_singleton _),b,
    by change Axial.H .x (start m h).pair ×₃ Axial.H .x v.pair=0; rw [f,cross_zero],
    by change B .x (start m h).pair ⋆₃ Axial.H .x v.pair=0; rw [f,dot_zero],
    ⟨rfl,midpoint m h⟩,⟨rfl,f⟩⟩

theorem injective (a : m.m₁=m.m₂) (h : ℝ) :
    Function.Injective (branch m h) := by
  intro t u e
  by_contra ne
  apply separated a h ne
  rw [←e]
  exact seed (valid a h t)

end
end Three.IsoPencil
