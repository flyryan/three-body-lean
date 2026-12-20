module

public import Strait.Interpolate

@[expose] public section
noncomputable section
namespace Strait
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable {f g d w : ps} {E A : ι→ι→ps}
variable {b₁ b₂ b₃ : ℕ→ℝ}
variable [Fintype ι]

lemma Lower.keep (u : Lower m X Y L (dirs X Y).card) (p : Plot X Y L)
    (s : Four.Physical m I q v) (ht : t∈I)
    (hq : Chords.Placed X Y (q t)) (hv : Chords.Placed X Y (v t)) :
    ∀ r∈I, Chords.Placed X Y (q r) ∧ Chords.Placed X Y (v r) := by
  have g := Chords.invariant (F:=Four.motion m) (z:=fun t => (q t,v t))
    (L.project.prodMap L.project) s.open_time s.interval
    (fun t h => (s.first _ h).prodMk (s.second _ h))
    (fun _ h => Four.law m (s.apart _ h))
    (fun z => Prod.ext (Chords.draw_iff.mpr ((L.fixed _).mp (L.closed z.2)))
      (Chords.draw_iff.mpr ((L.fixed _).mp (u.invariant p (L.closed z.1))))) ht
    (Prod.ext (Chords.draw_iff.mpr ((L.fixed _).mp ((p.arrangement _).mpr hq)))
      (Chords.draw_iff.mpr ((L.fixed _).mp ((p.arrangement _).mpr hv))))
  exact fun r h => ⟨(p.arrangement _).mp ((L.fixed _).mpr (Chords.draw_iff.mp
    (congrArg Prod.fst (g r h)))),(p.arrangement _).mp ((L.fixed _).mpr (Chords.draw_iff.mp
      (congrArg Prod.snd (g r h))))⟩

lemma Ledger.affine (l : Ledger m X Y L α β γ P B D J)
    (w : Regular (dirs X Y).card β) (s : Four.Physical m I q v) (ht : t∈I)
    (hq : Chords.Placed X Y (q t)) (hv : Chords.Placed X Y (v t)) :
    Chords.LocalAffine I q :=
  ⟨t,ht,X,Y,(s.open_time.eventually_mem ht).mono fun r h =>
    ((l.test w).2.keep l.toPlot s ht hq hv r h).1⟩

end Strait
