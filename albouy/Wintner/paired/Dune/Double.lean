module

public import Dune.Ratio

@[expose] public section
noncomputable section
namespace Dune
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
open Skiff Horizon Jetty
variable {ξ η : V ps} {α β γ : ps}
variable [Fintype ι]
def surround (m:ι→ℝ) (u:Row ι ℝ) (o i:ι) (q:ℝ→Row ι ℝ) (s:ℝ) :=
  residual m u o i (q s)

def inner (m:ι→ℝ) (u:Row ι ℝ) (o i:ι) (q v:ℝ→Row ι ℝ) (Z W N:V ℝ) :=
  twig (m o+m i) (Harbor.edge q o i) (Harbor.edge v o i)
    (surround m u o i q) Z W N

abbrev StudyView (m:ι→ℝ) (u:Row ι ℝ) (o i:ι) (q v:ℝ→Row ι ℝ) (Z W N A:V ℝ) :=
  Look (m o+m i) (Harbor.edge q o i) (Harbor.edge v o i)
    (Harbor.edge (acc m q) o i) (surround m u o i q) Z W N A

lemma orient (g:Quad u o i j k) (p:Study m I q v u)
    (b:Binary (m o+m i) (Harbor.edge q o i) (Harbor.edge v o i) Z A)
    (a:View Z W N) : StudyView m u o i q v Z W N A :=
  ⟨g.pair.duo p.toExterior,a,b,fun n=>feedback p.toExterior
    (p.all n).points g.pair (b.regular n)⟩

omit [Fintype ι] in
lemma Quad.plane (g:Quad u o i j k) (h:N ⬝ᵥ (u j-u o)=0) (t:N ⬝ᵥ (u k-u o)=0) :
    perpendicular N u := by
  have a (l:ι) : N ⬝ᵥ u l=N ⬝ᵥ u o := by
    rw [dotProduct_sub] at h t
    rcases g.all l with e|e|e|e
    · rw [e]
    · rw [e,g.same]
    · rw [e];exact sub_eq_zero.mp h
    · rw [e];exact sub_eq_zero.mp t
  intro l s;rw [dotProduct_sub,a l,a s,sub_self]

lemma normal_rise (h:perpendicular N u) (m:ι→ℝ) (o j:ι) :
    N ⬝ᵥ rise m u o j=0 := by
  rw [rise,dotProduct_smul,dotProduct_sub,on_force _ _ h,on_force _ _ h,sub_zero,smul_zero]

lemma gap_shift (p:StudyView m u o i q v Z W N A) (j:ι) :
    ∀ᶠ s in atTop,s • (Skiff.gap q o j s-Skiff.gap q i j s)=
      Skiff.unit (Harbor.edge q o i) s^2 • axis (Harbor.edge q o i) s := by
  filter_upwards [clock.eventually p.pos,eventually_gt_atTop (0:ℝ)] with s a b
  rw [Skiff.gap,Skiff.gap,sub_sub_sub_cancel_left,unit_sq,axis,direction,ray,smul_smul]
  simp only [point,Pi.smul_apply,←smul_sub,smul_smul]
  rw [show s*((s^3)⁻¹)=(radius (Harbor.edge q o i) (s^3)/s^2)*
    (radius (Harbor.edge q o i) (s^3))⁻¹ by field_simp]
  rfl

lemma split (g:Quad u o i j k) (p:Study m I q v u)
    (w:StudyView m u o i q v Z W N A) :
    Slice (Skiff.gap q i j) (Skiff.gap q o j) (axis (Harbor.edge q o i))
      (scaled (Harbor.edge q o i) Z) (fun t=>Skiff.unit (Harbor.edge q o i) t^2)
      (u j-u o) (rise m u o j) Z := by
  have l:=gap_stroke p i j
  have f:force m u i=force m u o:=by simp only [force,g.same]
  rw [rise,g.same,f] at l
  exact ⟨l,gap_stroke p o j,w.toBinary.line,w.toView.line,sub_ne_zero.mpr g.jo,
    gap_shift w j,scaled_axis w.toDuo Z,w.scaled_ne⟩

end Dune
