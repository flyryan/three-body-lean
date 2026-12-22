module

public import RayRuns

@[expose] public noncomputable section
namespace Drive.Ray
open Set
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Burrau
open ThreeBody.Release Ephem
open Seven (masses)
open Newton.Family (Box9)
open Newton.Radix (Ledger release)
open ThreeBody.Space.Tidal.Passage (first_box)

def Forecast (R : ℝ → ℝ) : Prop :=
  ∃ ν τ, Index R τ ν ∧
    (∀ i k, |ν*(τ (i+k)-τ i)-k*Real.pi| ≤ 7*(1/(32.6+0.9*i)^2)) ∧
    (∀ i k, |(τ (i+2*k)-τ (i+k))-(τ (i+k)-τ i)| ≤ 2/(32.6+0.9*i)^2) ∧
    {t ∈ Icc (72:ℝ) 8889 | deriv R t = 0}.ncard = 20502

theorem from_sample {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
    (H : MaximalFlight masses Q V D f) (ht : 72 ∈ D)
    (s : Sample (f 72) (deriv f 72)) : Forecast (rangeAt f) := by
  obtain ⟨ν,_,r,_,v⟩ := s.settings.common H ht
  have m : Model f ν := ⟨s,fun _ h => extend H ht s.check h,r,v⟩
  obtain ⟨τ,g⟩ := m.index
  exact ⟨ν,τ,g,m.run g,m.durations g,g.count⟩

/-- Retain the finite predictions on the very same motion. Each direction
uses its own proof of the launch condition and its own frequency. -/
theorem both {Q V : Triple3} (base : Ledger release Newton.Burrau.terminal)
    (cert : Ledger release fine)
    (hp : Box9 (1/2^1200) Q Seven.initial) (hv : Box9 (1/2^1200) V 0) :
    ∃! f, MaximalFlight masses Q V univ f ∧
      (∀ t, Newton.Apart (f t) (1/2500)) ∧
      (Windows (rangeAt f) ∧ Report (rangeAt f) ∧ Forecast (rangeAt f)) ∧
      (Windows (fun t => rangeAt f (-t)) ∧ Report (fun t => rangeAt f (-t)) ∧
        Forecast (fun t => rangeAt f (-t))) := by
  have one {Z : Triple3} {f : ℝ → Triple3} (h : Box9 (1/2^1200) Z 0)
      (H : MaximalFlight masses Q Z univ f) :
      Windows (rangeAt f) ∧ Report (rangeAt f) ∧ Forecast (rangeAt f) := by
    obtain ⟨i,s⟩ := launch_data cert hp h H
    exact ⟨Ephem.forward cert hp h H,Drive.record H i s,from_sample H i s⟩
  obtain ⟨f,w,_⟩ := first_box base hp hv
  have hb : Box9 (1/2^1200) (-V) 0 := fun i => by simpa using hv i
  obtain ⟨g,z,_⟩ := first_box base hp hb
  have nr : Nearby ((1/2^1200:ℚ):ℝ) Q V :=
    ⟨Newton.Radix.witness_radius,by push_cast; exact hp,by push_cast; exact hv⟩
  refine ⟨f,⟨w.maximal,w.clearance,one hv w.maximal,?_⟩,?_⟩
  · have e : (fun t => rangeAt f (-t)) = rangeAt g := by
      funext t
      unfold rangeAt
      rw [(flip_future nr.ordinary w.maximal z.maximal (mem_univ t)).2]
    rw [e]
    exact one hb z.maximal
  intro x hx
  exact funext fun t => (hx.1.unique w.maximal).2 (mem_univ t)

end Drive.Ray
