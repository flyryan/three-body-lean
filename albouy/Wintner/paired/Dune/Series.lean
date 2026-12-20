module

public import Dune.Macro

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
def Stroke (x:ℝ→V ℝ) (X A:V ℝ) := Tops x (ribbon X (-A))

lemma dot (a:Tops x ξ) (b:Tops y η) : Read (fun s=>x s ⬝ᵥ y s) (ξ ⬝ᵥ η) := by
  simp only [Matrix.vec3_dotProduct]
  exact (((a 0).mul (b 0)).add ((a 1).mul (b 1))).add ((a 2).mul (b 2))

lemma fixed (X:V ℝ) : Tops (fun _=>X) (constV X):=fun _=>Brine.fixed _

lemma project (a:Tops x (constV X)) (Z:V ℝ) : Read (fun s=>Z ⬝ᵥ x s) (pc (Z ⬝ᵥ X)):=by
  have h:=dot (fixed Z) a;rw [const_dot] at h;exact h

namespace Stroke

lemma onto (r:Stroke x X A) (Z:V ℝ) :
    Read (fun s=>Z ⬝ᵥ x s) (line (Z ⬝ᵥ X) (Z ⬝ᵥ A)) := by
  have h:=dot (fixed Z) r
  simp only [ribbon,dotProduct_sub,dotProduct_smul,smul_eq_mul,const_dot,
    dotProduct_neg,map_neg,neg_mul,sub_neg_eq_add,mul_comm px] at h
  exact h

lemma lim (r:Stroke x X A) : Tendsto x atTop (𝓝 X):=by
  apply tendsto_pi_nhds.mpr
  intro k
  simpa [ribbon,constV] using (r k).lim

lemma grid (r:Stroke x X A) (n:ℕ) : Grid n x := fun k=>(r k).all n

lemma wedge (a:Stroke x X A) (b:Stroke y Y B) :
    Stroke (fun s=>x s-y s) (X-Y) (A-B) := by
  intro k
  have h:=(a k).sub (b k)
  simp only [ribbon,constV,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
    map_sub,map_neg] at h ⊢
  convert h using 1;ring

end Stroke

end Dune
