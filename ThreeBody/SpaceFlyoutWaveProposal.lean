module

public import ThreeBody.SpaceFlyoutWaveValidator

/-! # A finite homological recurrence producing untrusted proposals -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
namespace Propose

/-- Multiply by i and divide by the signed rotation frequency.
No assertion about solvability of the homological equation is needed. -/
def oscillating (r : Row) : Row :=
  ⟨r.data.filterMap fun t =>
    let k := t.mode.turn
    if k == 0 then none else some ((t.times ⟨{i:=true},1⟩).scale (1/(k:ℚ)))⟩

def find (s : Series) (n : ℕ) : Row :=
  s.data.foldl (fun r d => if d.order == n then d.row + r else r) 0

def oscillatoryRadius : Row :=
  Row.scale (1/2) (Row.atom {a:=1,d:=1} + Row.atom {b:=1,c:=1})

def update (v : Rates) (pending : Series) (j : ℕ) (fast : Row) : Row × Row :=
  let shift := find (v.component .range).series 1
  let raw := (find pending (j+1) + Row.scale j (fast * shift)).collect
  let mean := raw.mean
  let correction := Row.scale (2/(j:ℚ)) (mean * Row.atom {e := -1})
  let next := oscillating ((raw-mean) - oscillatoryRadius*mean).collect
  (fast + correction, next)

/-- Products above the truncation are ignored here. The separate verifier
charges them to the final error. -/
def feed (C : Config) (v : Rates) (pending : Series) (j : ℕ) (r : Row) : Series :=
  let rest : Series := ⟨pending.data.filter (fun a => j+1 < a.order)⟩
  let channels : List Axis := [.left,.right,.barLeft,.barRight,.work,.pace]
  let pieces := channels.foldl (fun acc i =>
    let dr := r.diff j i
    (v.component i).series.data.foldl (fun tmp t =>
      if j+t.order ≤ C.order then Band.mk (j+t.order) (dr*t.row) :: tmp
      else tmp) acc) rest.data
  Series.trim ⟨pieces⟩

def step (C : Config) (v : Rates) (j : ℕ) (pending : Series) (fast : Row)
    (out : List Band) : ℕ → Series
  | 0 => ⟨⟨j,fast⟩::out⟩
  | n+1 =>
    let (full,next) := update v pending j fast
    let tail := if n == 0 then (0 : Series) else feed C v pending j full
    step C v (j+1) tail next (⟨j,full⟩::out) n

def make (C : Config) (v : Rates) := step C v 2 v.force.series 0 [] (C.order-2)

def measure (C : Config) (v : Rates) (P : Series) : Option ℚ :=
  let r := P.residual C v
  if (0 < C.order) && P.above 1 && (0 ≤ r.error) && r.cancel then some r.error else none

def solve (C : Config) : Option (Series × ℚ) := do
  let v ← Rates.build C
  let P := make C v
  let d ← measure C v P
  return (P,d)

theorem solved {C : Config} {P : Series} {d : ℚ} (h : solve C = some (P,d)) :
    verify C P = some d := by
  cases hv : Rates.build C with
  | none => simp [solve,hv] at h
  | some v =>
    cases hd : measure C v (make C v) with
    | none => simp [solve,hv,hd] at h
    | some t =>
      have he : make C v = P ∧ t = d := by simpa [solve,hv,hd] using h
      obtain ⟨rfl,rfl⟩ := he
      rw [verify,hv]
      exact hd

end Propose

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
