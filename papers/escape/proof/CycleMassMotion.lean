import CycleMassPermute

/-! Cycling commutes with acceleration and differentiation. -/
namespace Three.CycleMass
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid 
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


lemma pull_neg (m : Data) (c : ℝ) (x y : V ℝ) :
    (data m).pull c (x-y) = -m.pull c (y-x) := by
  unfold pull
  rw [reverse x y,←neg_sub y x,smul_neg]
  rfl

lemma gravity (m : Data) (p : Triple) :
    (data m).acceleration (body p)=body (m.acceleration p) := by
  apply Triple.ext
  · change (data m).pull m.m₃ (p.c-p.b)+(data m).pull m.m₁ (p.a-p.b)=_
    rw [pull_neg m _ p.a p.b]
    rfl
  · change (data m).pull m.m₁ (p.a-p.c)-(data m).pull m.m₂ (p.c-p.b)=_
    rw [pull_neg m _ p.a p.c]
    change -(m.pull m.m₁ (p.c-p.a))-m.pull m.m₂ (p.c-p.b) =
      -(m.pull m.m₁ (p.c-p.a)+m.pull m.m₂ (p.c-p.b))
    abel
  · change -((data m).pull m.m₂ (p.a-p.b)+(data m).pull m.m₃ (p.a-p.c))=_
    rw [pull_neg m _ p.a p.b,pull_neg m _ p.a p.c]
    change -(-m.pull m.m₂ (p.b-p.a) + -m.pull m.m₃ (p.c-p.a)) =
      m.pull m.m₂ (p.b-p.a)+m.pull m.m₃ (p.c-p.a)
    abel

lemma rate (h : TripleRate p u s) : TripleRate (body ∘ p) (body u) s :=
  ⟨h.b,h.c,h.a⟩

theorem motion (c : m.CartesianMotion I p w) :
    (data m).CartesianMotion I (body ∘ p) (body ∘ w) := by
  refine ⟨c.op,c.interval,fun _ e=>apart (c.apart _ e),
    fun _ e=>centered (c.center _ e),fun _ e=>centered (c.velocity _ e),
    fun _ e=>rate (c.first _ e),?_⟩
  intro t k
  rw [Function.comp_apply,gravity]
  exact rate (c.second _ k)

end
end Three.CycleMass
