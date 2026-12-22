import JetCount
import Lean.Util.CollectAxioms

/-! Independent statements using physical derivatives and the specified
joint level. In particular, there is no Jacobian hypothesis. -/
open Three Three.RealPhase MvPolynomial Set Filter Topology
open Three.RealPhase.Data hiding S

noncomputable section
private def m : Data := ⟨1,2,3,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
private def S := m.shell (148343/60) ![180,90,0]

example : ∃ a : Fin 8 → ℝ, ∀ᶠ b in 𝓝 a,
    ∃ I p w, m.CartesianMotion I p w ∧ (0:ℝ) ∈ I ∧ (p 0,w 0) ∈ S ∧
      (fun j : Fin 8 => iteratedDeriv j.val (fun u => (p u).a 2) 0) = b :=
  OneJet.rich.physical

example {I : Set ℝ} {p w : ℝ → Triple} (c : m.CartesianMotion I p w)
    (i : (0:ℝ) ∈ I) (h : (p 0,w 0) ∈ S) :
    (∀ P : MvPolynomial (Fin 8) ℝ, (∀ t ∈ I, eval
      (fun j : Fin 8 => iteratedDeriv j.val (fun u => (p u).a 2) t) P = 0) → P = 0) ↔
    cartEquations (Trace.arc I p w) = cartEquations S :=
  OneJet.rich.iff_single c i h

example : ∃ I p w, m.CartesianMotion I p w ∧ (0:ℝ) ∈ I ∧ (p 0,w 0) ∈ S ∧
    ∀ n (r : Fin (n+1) → ℝ),
      (∀ P : MvPolynomial (Bool ⊕ (Fin (n+1) × Fin 8)) ℝ,
        (∀ s t : ℝ, (∀ i, s + r i*t ∈ I) →
          eval (Sum.elim (fun b : Bool => if b then t else s)
            (fun ij => iteratedDeriv ij.2.val (fun u => (p u).a 2) (s+r ij.1*t))) P = 0) →
        P = 0) ↔ Function.Injective r :=
  OneJet.rich.universal

example {ι : Type} [Countable ι] {k : ι → ℕ} (r : ∀ j, Fin (k j) → ℝ)
    (nz : ∀ j i, r j i ≠ 0) (inj : ∀ j, Function.Injective (r j)) :
    ∃ z ∈ S, (∃ I p w, (0:ℝ) ∈ I ∧ (p 0,w 0) = z ∧ m.CartesianMotion I p w) ∧
      ∀ ⦃I p w s⦄, m.CartesianMotion I p w → s ∈ I → (p s,w s) = z →
        ∀ j (P : MvPolynomial (Unit ⊕ (Fin (k j) × Fin 8)) ℝ),
          (∀ t : ℝ, (∀ i, s + r j i*t ∈ I) →
            eval (Sum.elim (fun _ : Unit => t)
              (fun ij => iteratedDeriv ij.2.val (fun u => (p u).a 2) (s+r j ij.1*t))) P = 0) →
          P = 0 :=
  OneJet.rich.catalogue r nz inj
end

#print axioms Three.OneJet.full
#print axioms Three.OneJet.nearby
#print axioms Three.OneJet.Rich.physical
#print axioms Three.OneJet.Rich.iff_single
#print axioms Three.OneJet.Rich.iff_windows
#print axioms Three.OneJet.Rich.universal
#print axioms Three.OneJet.Rich.catalogue

open Lean Elab Command in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for mod in [`JetCircuit, `JetRank, `JetTable, `JetInverse, `JetNewton, `JetSheet,
      `JetImage, `JetPhysical, `JetDates, `JetCount] do
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    for ci in env.header.moduleData[i.toNat]!.constants do
      if ci.isAxiom then throwError "project axiom {ci.name}"
      for a in ← Lean.collectAxioms ci.name do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "unapproved axiom {a} at {ci.name}"
