module

public import Jetty.Beam

@[expose] public section
noncomputable section
namespace Jetty
open Set Filter Topology Horizon Brine
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {f g h k : ℝ→ℝ} {A B C E F K H : ps} {x a b c : ℝ}
variable {Ω:Type} [Field Ω] {w v:Profile}
variable {P:Spot Ω w} {u y z d e r:Ω}
def Regular (A:ps) : Prop :=
  ∀ {Ω:Type} [Field Ω] {w:Profile} (P:Spot Ω w), ∃ y:Ω, Clear P A y

def Mild (A:ps) : Prop :=
  ∀ {Ω:Type} [Field Ω] {w:Profile} (P:Spot Ω w), ∃ y:Ω, Pole P 3 A y

lemma Regular.fixed (a:ℝ) : Regular (pc a) := fun _=>⟨_,Clear.fixed a⟩
lemma Regular.coordinate : Regular px := fun _=>⟨_,Clear.variableX⟩
lemma Regular.line (a b:ℝ) : Regular (Jetty.line a b) :=
  fun P=>⟨_,Clear.line P a b⟩
lemma Regular.ray (h:Ray A a x) : Regular A := fun P=>⟨_,P.ray h⟩

lemma Regular.add (a:Regular A) (b:Regular B) : Regular (A+B) := by
  intro _ _ _ P
  obtain ⟨_,g⟩:=a P
  obtain ⟨_,h⟩:=b P
  exact ⟨_,g.add h⟩

lemma Regular.mul (a:Regular A) (b:Regular B) : Regular (A*B) := by
  intro _ _ _ P
  obtain ⟨_,g⟩:=a P
  obtain ⟨_,h⟩:=b P
  exact ⟨_,g.mul h⟩

lemma Mild.branch (b:Branch v (denom v) (invr v)) : Mild (invr v^3) :=
  fun P=>P.weak b (by decide)

lemma Mild.add (a:Mild A) (b:Mild B) : Mild (A+B) := by
  intro _ _ _ P
  obtain ⟨_,g⟩:=a P
  obtain ⟨_,h⟩:=b P
  exact ⟨_,g.add h⟩

lemma Mild.sub (a:Mild A) (b:Mild B) : Mild (A-B) := by
  intro _ _ _ P
  obtain ⟨_,g⟩:=a P
  obtain ⟨_,h⟩:=b P
  exact ⟨_,g.sub h⟩

lemma Mild.mul (a:Regular A) (b:Mild B) : Mild (A*B) := by
  intro _ _ _ P
  obtain ⟨_,g⟩:=a P
  obtain ⟨_,h⟩:=b P
  exact ⟨_,h.times g⟩

end Jetty
