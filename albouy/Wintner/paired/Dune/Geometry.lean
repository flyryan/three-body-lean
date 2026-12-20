module

public import Dune.Photograph

@[expose] public section
noncomputable section
namespace Dune
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
def piece (Z W:V ℝ) (m:ℝ) (X P:V ℝ) : Stern.Edge :=
  ⟨m,len X,Z ⬝ᵥ X,W ⬝ᵥ X,Z ⬝ᵥ P,W ⬝ᵥ P⟩

lemma View.good (s:View Z W N) (m:0<a) (j:X≠0) (u:N ⬝ᵥ X=0) (P:V ℝ) :
    (piece Z W a X P).Good := ⟨m,len_pos j,s.coordinates u⟩

lemma stretch (g:e.Good) (h:g₀.Good) (v:Quay.orient e g₀≠0)
    (w:g₀.b*e.y=e.b*g₀.y) : ∃ j u v,Stern.Stretch j u v e ∧ Stern.Stretch j u v g₀ := by
  let D:=Quay.orient e g₀
  refine ⟨(e.x*g₀.b-e.b*g₀.x)/D,(e.a*g₀.y-e.y*g₀.a)/D,(e.a*g₀.x-e.x*g₀.a)/D,
    ⟨g,?_,?_⟩,⟨h,?_,?_⟩⟩
  · unfold D;field_simp;unfold Quay.orient;ring
  · unfold D;field_simp;unfold Quay.orient;linear_combination e.a*w
  · unfold D;field_simp;unfold Quay.orient;ring
  · unfold D;field_simp;unfold Quay.orient;linear_combination g₀.a*w

lemma Photo.lens (s:Photo Z W N X Y) (h:Z ⨯₃ fit X Y Z P Q=0) (m₁:0<a) (m₂:0<c) :
    ∃ j u v,Stern.Stretch j u v (piece Z W a X P) ∧ Stern.Stretch j u v (piece Z W c Y Q) :=
  stretch (s.toView.good m₁ s.first_ne s.one P) (s.toView.good m₂ s.last_ne s.two Q)
    s.base (s.coasts h)

lemma PointPull (p : P=Stern.base b c (piece Z W d X P) (piece Z W a Y Q) • X+
    Stern.cross c (piece Z W a Y Q) • Y) :
    Stern.Pull b c (piece Z W d X P) (piece Z W a Y Q) := by
  constructor
  · simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul] using!
      congrArg (fun x=>Z ⬝ᵥ x) p
  · simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul] using!
      congrArg (fun x=>W ⬝ᵥ x) p

end Dune
