import DoubleFinal
import Lean.Util.CollectAxioms

/-! Contract stated directly on the supplied data and physical observations. -/
namespace Contract
noncomputable section
open Three Three.RealPhase Three.RealPhase.Data Set Filter Topology MvPolynomial

def data : Data := ⟨1,2,3,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def position : Triple := ⟨![-1,-2,0], ![2,-2,0], ![-1,2,0]⟩
def velocity : Triple := ⟨![-10,-20,-15], ![20,-20,-15], ![-10,20,15]⟩

abbrev Component := Bool × Fin 3 × Fin 3
abbrev SymbolsAtTwo (α : Type) := Option (Fin 2 × α)

def cart (r : Snapshot) (j : Component) : ℝ :=
  let p := if j.1 then r.2 else r.1
  ![p.a,p.b,p.c] j.2.1 j.2.2

def augmented (r : Snapshot) : Component ⊕ Bool × Edge → ℝ
  | .inl j => cart r j
  | .inr (b,e) =>
    let d := RealPhase.dist r.1.pair e
    if b then d⁻¹ else d

def observation {α : Type} (read : Snapshot → α → ℝ) (t : ℝ) (z : Fin 2 → Snapshot) :
    SymbolsAtTwo α → ℝ
  | none => t
  | some (d,j) => read (z d) j

def test {α : Type} (read : Snapshot → α → ℝ) (p v : ℝ → Triple) :=
  ∀ f : MvPolynomial (SymbolsAtTwo α) ℝ,
    (∀ᶠ t in 𝓝 (0:ℝ), eval (observation read t ![(p t,v t),(p (2*t),v (2*t))]) f=0) ↔
    ∀ s (z : Fin 2 → Snapshot), (∀ j,z j ∈ data.shell (148343/60) ![180,90,0]) →
      eval (observation read s z) f=0

example {I : Set ℝ} {p v : ℝ → Triple} (c : data.CartesianMotion I p v)
    (i : 0∈I) (x : p 0=position) (y : v 0=velocity) :
    test cart p v ∧ test augmented p v :=
  ⟨Doubling.cartesian c i x y,Doubling.positive c i x y⟩

example :
    ∃ I p v, data.CartesianMotion I p v ∧ Ici 0 ⊆ I ∧ p 0=position ∧ v 0=velocity ∧
      equationsOf (Trace.arc I p v)=equationsOf (data.shell (148343/60) ![180,90,0]) ∧
      test cart p v ∧ test augmented p v :=
  Doubling.realized

-- Check the original Several Dates encoding separately.
example {I : Set ℝ} {p v : ℝ → Triple} (c : data.CartesianMotion I p v)
    (i : 0∈I) (x : p 0=position) (y : v 0=velocity) (f : Sampled.Poly 2) :
    (∀ᶠ t in 𝓝 (0:ℝ),Sampled.point t ![(p t,v t),(p (2*t),v (2*t))] f=0) ↔
    ∀ s (z : Fin 2 → Snapshot), (∀ j,z j ∈ data.shell (148343/60) ![180,90,0]) →
      Sampled.point s z f=0 :=
  DoubleLocal.exact_ideal c i x y f

end
end Contract

#print axioms Three.DoubleLocal.exact_ideal
#print axioms Three.Doubling.cartesian
#print axioms Three.Doubling.positive
#print axioms Three.Doubling.realized

open Lean Elab Command in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for mod in env.header.moduleNames do
    unless mod.toString.startsWith "Double" do continue
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    for ci in env.header.moduleData[i.toNat]!.constants do
      if ci.isAxiom then throwError "project axiom {ci.name}"
      for a in ← Lean.collectAxioms ci.name do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "unapproved axiom {a} at {ci.name}"
    count := count + 1
  unless count == 33 do throwError "expected 33 proof modules, found {count}"
