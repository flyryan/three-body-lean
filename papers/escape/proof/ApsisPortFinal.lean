import ApsisPortChart

/-! The positive part of a Kepler orbit forces agreement on the other signed branch. -/
namespace Three.ApsisPort
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView PhasePath
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {X₁ X₂ : ℝ→V ℝ} {g : ℝ→ℝ}


theorem both (f : ApsisView.Frame m k H a B S) (i : T⊆S) (p : LineComplete.polynomial m T)
    (g : m.Persists T) (h : A∈readings k H T) (u : ApsisSheet.unit H N)
    (d : denom k A N≠0) : at_sign m k H a B A N∈T := by
  have v : ∀ r∈T,m.Valid r:=fun r q=>f.physical r (i q)
  have e:=perpendicular f i h
  obtain ⟨X,x,y⟩:=admitted f A
  obtain ⟨P,w,b,c,q⟩:=connect f.moving x u
  have z : Regular (fun s=>denom k A (P s)):=(Regular.const k).add (w.dot (const A))
  have j : 0<denom k A (P 0):=b.symm ▸ y
  have l : denom k A (P 1)≠0:=c.symm ▸ d
  apply (PhaseWhole.equations v).mp p _ (f.physical _ (member f u d))
  intro F hF
  rw [←c]
  apply (test (coords w j.ne' l m a B H) F).vanish
  filter_upwards [z.cont.eventually (lt_mem_nhds j)] with s hs
  apply cart_iff.mp hF
  apply (criterion f i p.sliced).mp g _ (member f (q s) (ne_of_gt hs))
  rw [measured f e (q s) (ne_of_gt hs),ite_eq_left hs]
  exact h

theorem second (f : ApsisView.Frame m k H a B S) (i : T⊆S) (p : LineComplete.polynomial m T)
    (g : m.Persists T) (h : A∈readings k H T) (u : ApsisSheet.unit H N)
    (d : denom k A N<0) : A+(2*k) • N∈readings k H T :=
  ⟨_,both f i p g h u d.ne,(measured f (perpendicular f i h) u d.ne).trans
    (ite_eq_right d.not_gt)⟩

end
end Three.ApsisPort
