module

public import Moor.Inverse

@[expose] public section
noncomputable section
namespace Moor
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
open Skiff Horizon Jetty
variable {ξ η : V ps} {α β γ : ps}
variable [Fintype ι]
variable {X₁ X₂ X₃:Quay.Path}
open Dune
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
variable {r μ s : ℝ}
variable {f₀ g : ℝ→V ℝ} {σ τ κ χ : ps}
local notation "hh" => (pc (1/2:ℝ))
def Clear (x:ℝ→V ℝ) (ξ:V ps) : Prop :=∀ k,Bare (fun s=>x s k) (ξ k)
namespace Clear
lemma tops (h:Clear x ξ) : Tops x ξ:=fun k=>(h k).start
lemma dot (p:Clear x ξ) (q:Clear y η): Bare (fun s=>x s ⬝ᵥ y s) (ξ ⬝ᵥ η):=by
  simp only [Matrix.vec3_dotProduct]
  exact (((p 0).prod (q 0)).plus ((p 1).prod (q 1))).plus ((p 2).prod (q 2))
lemma const (A:V ℝ): Clear (fun _=>A) (constV A):=fun _=>Triple.const _
lemma onto (p:Clear x ξ) (A:V ℝ): Bare (fun s=>A ⬝ᵥ x s) (constV A ⬝ᵥ ξ) :=
  (const A).dot p
lemma sub (p:Clear x ξ) (t:Clear y η): Clear (fun s=>x s-y s) (ξ-η):=
  fun i=>(p i).minus (t i)
lemma add (p:Clear x ξ) (t:Clear y η): Clear (fun s=>x s+y s) (ξ+η):=
  fun i=>(p i).plus (t i)
lemma scale (p:Clear x ξ) (t:Bare r₀ α): Clear (fun s=>r₀ s • x s) (α • ξ):=
  fun i=>t.prod (p i)
lemma change (p:Clear x ξ) (b:Tops x η):Clear x η:=by
  have e:ξ=η:=funext fun i=>(p.tops i).unique (b i)
  exact e ▸ p

lemma pair_axis (p:Look c z w f₀ f Z W N A) :
    Clear (axis z) (constV Z):=by
  intro i
  have q:=p.toBinary
  have e:=q.toCompass
  apply Bare.damped (q.line i) _ (ray_deriv p.toDuo i)
  intro n
  exact ((track_const n 3).div ((q.regular n).size.pow 4)
    ((Skiff.scale p.toDuo e).pow 4) (pow_ne_zero 4 (pos p.mass).ne')).mul
    (((arm_grid p.toDuo e q.regular p.feedback n).cross (q.regular n).direction) i)

lemma pair_unit (p:Look c z w f₀ f Z W N A) :
    Bare (Skiff.unit z) (row (Skiff.unit z) 0):=by
  have e:=p.toBinary
  have r:=head (f:=Skiff.unit z) (fun n=>(e.regular n).size)
  have l:=tendsto_nhds_unique r.lim (Skiff.scale p.toDuo e.toCompass)
  apply Bare.cube r (l.trans_ne (pos p.mass).ne')
  exact Bare.resonant e.stretch (fun n=>(track_const _ _).mul
    (enhanced_all p.toDuo e.toCompass e.regular p.feedback n)) (lamp p.toDuo)

lemma home (p:Study m I q v u) (i:ι) :
    Clear (Skiff.home m u q i) (fun k=>pc (u i k)+pc (3*(-force m u i k))*px):=by
  intro k
  have e:=p.toExterior
  have h:=fun n=>(p.all n).points
  exact Bare.resonant (home_read e h i k) (fun n=> (track_const n 3).mul
    (gain_track e (h n) i k)) (position_rule e i k)
end Clear

end Moor
