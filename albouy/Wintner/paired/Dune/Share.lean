module

public import Dune.Radical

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
lemma View.dot (p:View Z W N) (h:N ⬝ᵥ X=0) (Y:V ℝ) :
    Y ⬝ᵥ X=(Z ⬝ᵥ Y)*(Z ⬝ᵥ X)+(W ⬝ᵥ Y)*(W ⬝ᵥ X) := by
  conv_lhs=>rw [p.horizontal h]
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_comm Y Z,
    dotProduct_comm Y W];simp only [smul_eq_mul];ring

lemma View.profile (p:View Z W N) (h:N ⬝ᵥ X=0) (k:N ⬝ᵥ A=0) (a:ℝ) :
    (piece Z W a X A).path=Horizon.profile X (-A):=by
  unfold Stern.Edge.path piece Horizon.profile
  simp only [len_sq,neg_dotProduct,dotProduct_neg,neg_neg,Prod.mk.injEq]
  rw [p.dot h A,p.dot k A,p.dot h X]
  constructor <;> congr 1 <;> ring

def Safe (e:Stern.Edge) := Branch e.path (denom e.path) (invr e.path)
def channel (e:Stern.Edge) (s:ℝ→V ℝ) := Read (fun t=>(len (s t))⁻¹) (pc e.r⁻¹*invr e.path)

lemma Stroke.inverse (p:View Z W N) (h:N ⬝ᵥ X=0) (k:N ⬝ᵥ A=0) (a:ℝ)
    (t:Stroke x X A) (f:X≠0) :
    Safe (piece Z W a X A) ∧ channel (piece Z W a X A) x := by
  unfold Safe channel
  rw [p.profile h k]
  exact normal_branch t f

lemma Stroke.light (h:Stroke x X A) (j:X≠0) (W:V ℝ) (a:ℝ) :
    Quay.Light (fun s=>W ⬝ᵥ leg a (x s)) := by
  obtain ⟨e,y⟩:=normal_branch h j
  have p:=((Brine.fixed a).mul (y.pow 3)).mul (h.onto W)
  refine ⟨_,p.congr ?_,?_⟩
  · filter_upwards with s; simp only [Skiff.leg,dotProduct_smul,smul_eq_mul]
  · rw [mul_pow,mul_comm _ (line _ _),←map_pow]
    exact fun P=>Mild.mul (Regular.line _ _) (Mild.mul (Regular.fixed _)
      (Mild.mul (Regular.fixed _) (Mild.branch e))) P

end Dune
