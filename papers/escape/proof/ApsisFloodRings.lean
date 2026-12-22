import ApsisFloodUnit

/-! A strict exterior reading produces two freely chosen unit steps within the image. -/
namespace Three.ApsisFlood
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView ApsisPort ApsisImage PhasePath
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {E : Set (V ℝ)}


variable (f : ApsisView.Frame m k H a B S) (i : T⊆S) (p : LineComplete.polynomial m T)
    (g : m.Persists T)

include f i p g

lemma ring_of (j : A∈readings k H T) (w : k^2<A ⋆₃ A) (u : ApsisSheet.unit H N) :
    A+(2*k) • N∈readings k H T := by
  obtain ⟨X,x,d,_⟩:=exposed f.attractive w (perpendicular f i j)
  obtain ⟨P,v,b,c,q⟩:=connect f.moving x u
  have z : Regular (fun s=>denom k A (P s)):=(Regular.const k).add (v.dot (ApsisPort.const A))
  have y : denom k A (P 0)<0:=b.symm ▸ d
  rw [←c]
  apply (ApsisImage.algebraic f i p g).extrapolate
    ((ApsisPort.const A).add (v.scale (.const (2*k))))
  filter_upwards [z.cont.eventually (gt_mem_nhds y)] with s hs
  exact ApsisPort.second f i p g j (q s) hs

lemma rings (j : A∈readings k H T) (w : k^2<A ⋆₃ A)
    (u : ApsisSheet.unit H N) (h : ApsisSheet.unit H L) :
    A+(2*k) • N+(2*k) • L∈readings k H T := by
  obtain ⟨X,x,_,e⟩:=exposed f.attractive w (perpendicular f i j)
  have t : ApsisSheet.unit H ((-1:ℝ) • X):=by
    constructor
    · rw [mul_dot,dot_mul,x.1];norm_num
    rw [dot_mul,x.2,mul_zero]
  obtain ⟨P,v,b,c,q⟩:=connect f.moving t u
  let Y:=fun s=>A+(2*k) • P s
  have z : triple Y:=(ApsisPort.const A).add (v.scale (.const (2*k)))
  have y : k^2<Y 0 ⋆₃ Y 0:=by unfold Y;rw [b];exact e
  rw [←c]
  apply (ApsisImage.algebraic f i p g).extrapolate (z.add (ApsisPort.const ((2*k) • L)))
  filter_upwards [(z.dot z).cont.eventually (lt_mem_nhds y)] with s hs
  exact ring_of f i p g (ring_of f i p g j w (q s)) hs h

end
end Three.ApsisFlood
