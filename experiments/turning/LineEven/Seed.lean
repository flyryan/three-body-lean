module

public import LineEven.Read
public import LineSeries.Travel

@[expose] public section
namespace LineEven
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard
open LineSite (K31 Falls At4 init shape31 shape_at small link system)

open LineBasis LineArea

def seed (s a : K31) := init nodes (shape31 s)
  (fun i=>a*n31 s i) cube (a*l31 s) (pitch31 s a) (square31 s a)

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 31] {G : Frame}

variable {t m : ℝ} {s a : K31}

namespace Node
variable (h : Node A G t m s a)
include h

lemma along : At4 A h.good.pivot.T (shape31 s) :=
  shape_at h.dir

lemma stages : LineSeries.Paired (link A) (system h.good.pivot) (seed s a) 9 := by
  refine ⟨h.near.base,h.along,fun i=>?_,fun i=>?_,h.near.radii,h.near.square,
    LineSite.Falls.one,h.square_at,?_,?_,?_⟩
  · exact (LineSite.Falls.nat 2).mul ((h.pitch_at.mul (h.near.base i)).add (h.along i))
  · exact h.size.mul (h.near.atN h.dir i)
  · intro n hn
    have z : ((n+1:ℕ):K31)≠0 := by rw [Nat.cast_add,Nat.cast_one];exact small (by omega)
    exact ((LineSite.Falls.nat (n+1)).mul ((LineSite.Falls.nat (n+1)).add LineSite.Falls.one)).inv
      (mul_ne_zero z (small (by omega)))
  · intro n _
    have b:=LineSite.Falls.nat (A:=A) (n+1)
    exact (LineSite.Falls.one.sub ((b.mul (b.sub LineSite.Falls.one)).div (.nat 2) (by decide))).mul h.rate
  intro n hn k _
  exact ((((LineSite.Falls.nat 3).mul ((LineSite.Falls.nat k).add .one)).add
    ((LineSite.Falls.nat 2).mul (.nat (n-k)))).neg).div
      ((LineSite.Falls.nat 2).mul ((LineSite.Falls.nat n).add .one)) (mul_ne_zero (by decide) (small (by omega)))

lemma reads {n : ℕ} (e : n≤10) :
    Falls A (LineSeries.output (system h.good.pivot) n) (LineSeries.output (seed s a) n) :=
  h.stages.row (n:=n) (by omega)

end Node

end

end LineEven
