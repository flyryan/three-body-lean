import Stored
import ThreeBody.SpaceFlyoutCoulombImpactProgPhysical

/- Exact rational comparison of two finite algorithms, including formal inputs
which need not describe any physical system. -/

open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries

def report (p : Program.Input ℚ) (n : ℕ)
    (v : Array (Gram.Cell ℚ)) (s : Array (Program.Layer ℚ)) (w : Gram.Stored.Memo p) : IO Unit := do
  let t₀ ← IO.monoMsNow
  let mut printed := #[]
  for i in [:n+1] do
    let g := Gram.read p (Gram.table v) i
    let u := Program.fetch p s
    let f := p.I * (u i).c + p.Λ * (if 4 ≤ i then (u (i-4)).a else 0)
    if g ≠ f ∨ g ≠ Gram.Stored.result w i then throw (IO.userError s!"disagreement at {i}: {g} and {f}")
    printed := printed.push (toString g)
  IO.println (String.intercalate " " printed.toList)
  IO.println s!"read-ms {(← IO.monoMsNow)-t₀}"

/-- Force just the finite tables, so each coefficient is generated once. -/
def compareRows (p : Program.Input ℚ) (n : ℕ) : IO Unit := do
  let t₀ ← IO.monoMsNow
  let s := Program.fill p n
  IO.println s!"scalar-size {s.size} ms {(← IO.monoMsNow)-t₀}"
  let t₁ ← IO.monoMsNow
  let v := Gram.fill p n
  IO.println s!"vector-size {v.size} ms {(← IO.monoMsNow)-t₁}"
  let t₂ ← IO.monoMsNow
  let w := Gram.Stored.run p n
  let last := Gram.Stored.result w n
  IO.println s!"stored-order {n} ms {(← IO.monoMsNow)-t₂} terminal {last}"
  report p n v s w

def trial : Program.Input ℚ := ⟨1,1,1/2,5/7,-3,1,4,2,4,3,5⟩
#eval compareRows trial 30
