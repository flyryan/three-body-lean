module

public import LineBox.Sample

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical

def halfReject (v : Table Ball) :=
  away (pivot v) && away (sweep v 7 1 (pitch v)) && away (residualTilt count v)

def zeroReject (v : Table Ball) :=
  away (sweep v 8 2 (fun _=>0)) && away (residualFlat count v)

namespace Rows
variable {v : Table Ball} {w : Table ℝ} {n k : ℕ} {U : Ball→Ball} {V : ℝ→ℝ}

lemma first (h : Rows v w) : Covers (pivot v) (pivot w) :=
  (h 6 1 (by decide) (.inl rfl) Covers.one Covers.one Covers.zero).sub
    (h 6 1 (by decide) (.inl rfl) Covers.one Covers.zero Covers.zero)

lemma solve (h : Rows v w) : Maps (pitch v) (pitch w) :=
  fun {_ _} a=>(Covers.zero.sub (h 6 1 (by decide) (.inl rfl) a Covers.zero Covers.zero)).div
    h.first

lemma diff (h : Rows v w) (hn : n≤9) (hk : k=1 ∨ k=2) (s : Maps U V) :
    Covers (sweep v n k U) (sweep w n k V) :=
  (h n k hn hk Covers.one (s Covers.one) Covers.one).sub
    (h n k hn hk Covers.one (s Covers.one) Covers.zero)

lemma solveNext (h : Rows v w) (hn : n≤9) (hk : k=1 ∨ k=2) (s : Maps U V) :
    Maps (width v n k U) (width w n k V) :=
  fun {_ _} a=>(Covers.zero.sub (h n k hn hk a (s a) Covers.zero)).div (h.diff hn hk s)

lemma tilt (h : Rows v w) (ok : halfReject v=true) : rejectsTilt w := by
  have dg:=h.diff (n:=7) (k:=1) (by decide) (.inl rfl) h.solve
  have wq:=h.solveNext (n:=7) (k:=1) (by decide) (.inl rfl) h.solve
  have e : Covers (residualTilt count v) (residualTilt embed w) :=
    eliminates (fun {_ _} a=>h 8 1 (by decide) (.inl rfl) a (h.solve a) (wq a))
      (fun {_ _} a=>h 9 1 (by decide) (.inl rfl) a (h.solve a) (wq a))
  simp only [halfReject,Bool.and_eq_true] at ok
  exact ⟨h.first.nonzero ok.1.1,dg.nonzero ok.1.2,e.nonzero ok.2⟩

lemma flat (h : Rows v w) (ok : zeroReject v=true) : rejectsFlat w := by
  have z : Maps (fun _=>0) (fun _=>0) := fun {_ _} _=>Covers.zero
  have dg:=h.diff (n:=8) (k:=2) (by decide) (.inr rfl) z
  have wq:=h.solveNext (n:=8) (k:=2) (by decide) (.inr rfl) z
  have e : Covers (residualFlat count v) (residualFlat embed w) :=
    eliminates (fun {_ _} a=>a.mul (h 7 1 (by decide) (.inl rfl) a Covers.zero (wq a)))
      (fun {_ _} a=>h 9 1 (by decide) (.inl rfl) a Covers.zero (wq a))
  simp only [zeroReject,Bool.and_eq_true] at ok
  exact ⟨dg.nonzero ok.1,e.nonzero ok.2⟩
end Rows

end LineBox
