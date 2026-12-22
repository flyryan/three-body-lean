import RateSharpDate

/-! A scalene escape with exactly one finite date, either in a plane or in space. The initial relative velocity diagram is prescribed. -/
namespace Three.RateSharp
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap RateRigid RateShoot RateDate ExitPlane RateWitness
variable {m : Data} {q v b : Point} {a E s : ℝ} {I : Set ℝ} {p w : ℝ → Triple} {ℓ : V ℝ} {S : Set Snapshot}


def exampleAt (m : Data) (q v : Point) (a : ℝ) :=
  ∃ (I : Set ℝ) (p w : ℝ → Triple) (b : Point),
    m.CartesianMotion I p w ∧ Ici (0:ℝ) ⊆ I ∧ Scalene b ∧
      Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b) ∧
      (p 0).pair=q ∧ (w 0).pair=v ∧
      ((∃ n : V ℝ,n≠0 ∧ inPlane n (p 0,w 0)) ↔ a=0) ∧
      instant (p 0) (w 0) ∧ m.angular (p 0) (w 0)≠0 ∧
      uniqueAt 0 I p w (Trace.hull m (p 0,w 0)) ∧
      ∀ (E : ℝ) (ℓ : V ℝ) (S : Set Snapshot),S ⊆ m.shell E ℓ →
        m.Persists S → m.algebraicOnEnergy E S → (p 0,w 0)∈S → uniqueAt 0 I p w S

theorem sharp (m : Data) (h : Scalene v) (a : ℝ) :
    ∀ᶠ d : ℝ in atTop,exampleAt m (d • base v a) v a := by
  filter_upwards [sharp_launch m h a] with d c
  obtain ⟨⟨I,p,w,b,f,j,g,l,x,y⟩,T⟩:=c
  obtain ⟨u,o⟩:=T _ _ x y
  have i : (0:ℝ)∈I:=j self_mem_Ici
  have k : ∀ᶠ t in atTop,t∈I:=(eventually_ge_atTop (0:ℝ)).mono fun _ e=>j e
  have v : (p 0,w 0)∈m.shell (m.energy (p 0) (w 0)) (m.angular (p 0) (w 0)) :=
    ⟨⟨f.apart _ i,f.center _ i,f.velocity _ i⟩,rfl,rfl⟩
  obtain ⟨z,r⟩:=at_turn f i k g l u (Trace.level v)
    (Trace.persistent _ _) (Trace.closed v) (Trace.seed v.1)
  exact ⟨I,p,w,b,f,j,g,l,x,y,o,u,z,r,fun _ _ _ s t a b=>(at_turn f i k g l u s t a b).2⟩

end
end Three.RateSharp
