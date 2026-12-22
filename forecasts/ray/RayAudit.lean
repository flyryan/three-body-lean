import RayResult
import Lean.Util.CollectAxioms

open Set Real ThreeBody ThreeBody.Space ThreeBody.Release
noncomputable section
private def data : Masses := ⟨3,4,5,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
private def start : Triple3 :=
  (Seven.vector 1 3 0,Seven.vector (-2) (-1) 0,Seven.vector 1 (-1) 0)
private def distance (f : ℝ → Triple3) (t : ℝ) := ‖(f t).2.2-(f t).2.1‖

private def claim (r : ℝ → ℝ) :=
  r 1000 ∈ Ioo 0.647 0.803 ∧
  {t ∈ Icc (72:ℝ) 8889 | deriv r t = 0}.ncard = 20502 ∧
  {t ∈ Icc (72:ℝ) 8889 | IsLocalMax r t}.ncard = 10251 ∧
  {t ∈ Icc (72:ℝ) 8889 | IsLocalMin r t}.ncard = 10251 ∧
  ∃ ν : ℝ, |ν-7.305105| ≤ 0.000174 ∧ ∃ τ : ℕ → ℝ, StrictMono τ ∧
    (∀ t, 72 ≤ t ∧ deriv r t = 0 ↔ ∃ i, τ i = t) ∧
    (∀ i, |ν*(τ i-72)-(π/3-0.0941+i*π+0.8060134)| ≤ 0.016) ∧
    (∀ i k, |ν*(τ (i+k)-τ i)-k*π| ≤ 7*(1/(32.6+0.9*i)^2)) ∧
    (∀ i k, |(τ (i+2*k)-τ (i+k))-(τ (i+k)-τ i)| ≤ 2/(32.6+0.9*i)^2) ∧
    (∀ i, IsLocalMax r (τ (2*i)) ∧ ¬ IsLocalMin r (τ (2*i)) ∧
      r (τ (2*i)) ∈ Ioo 1.0976 1.0999) ∧
    (∀ i, IsLocalMin r (τ (2*i+1)) ∧ ¬ IsLocalMax r (τ (2*i+1)) ∧
      r (τ (2*i+1)) ∈ Ioo 0.00519 0.00730)

private lemma check {r : ℝ → ℝ} (h : Drive.Ray.Record r) : claim r := by
  obtain ⟨v,_,ν,τ,g,d,e,c⟩ := h
  exact ⟨v.2.1,c,g.extrema.1,g.extrema.2,ν,g.rate,τ,g.order,g.critical,g.phase,d,e,g.peak,g.valley⟩

example {Q V : Triple3}
    (hp : ∀ i, |Q.1 i-start.1 i| ≤ 1/2^1200 ∧ |Q.2.1 i-start.2.1 i| ≤ 1/2^1200 ∧
      |Q.2.2 i-start.2.2 i| ≤ 1/2^1200)
    (hv : ∀ i, |V.1 i| ≤ 1/2^1200 ∧ |V.2.1 i| ≤ 1/2^1200 ∧ |V.2.2 i| ≤ 1/2^1200) :
    ∃! f, MaximalFlight data Q V univ f ∧ (∀ t, Newton.Apart (f t) (1/2500)) ∧
      claim (distance f) ∧ claim (fun t => distance f (-t)) := by
  have h : Newton.Family.Box9 (1/2^1200) V 0 := by
    intro i
    simpa using hv i
  obtain ⟨f,⟨w,a,x,y⟩,_⟩ := Drive.Ray.spatial (Q:=Q) hp h
  exact ⟨f,⟨w,a,check x,check y⟩,fun _ z => funext fun t =>
    (z.1.unique w).2 (mem_univ t)⟩
end

#print axioms Ephem.Settings.common
#print axioms Ephem.Settings.joint
#print axioms Drive.Ray.from_sample
#print axioms Drive.Ray.spatial
#print axioms Drive.Ray.rest

open Lean Elab Command in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for mod in [`RayEnergy, `RayPhase, `RayGrid, `RayCross, `RayIndex, `RayRuns, `RayRelease,
      `RayResult] do
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    for ci in env.header.moduleData[i.toNat]!.constants do
      if ci.isAxiom then throwError "project axiom {ci.name}"
      for a in ← Lean.collectAxioms ci.name do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "unapproved axiom {a} at {ci.name}"
