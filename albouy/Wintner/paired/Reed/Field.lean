module

public import Reed.Scale

@[expose] public section
noncomputable section
namespace Reed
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
omit [Fintype ι] in
lemma sum (L:Finset ι) (X:ι→ℝ→ℝ) (x:ι→ℝ)
    (b:∀ i∈L,Read (X i) (pc (x i)*α)):
    Read (fun s=>∑ i∈L,X i s) (pc (∑ i∈L,x i)*α):=by
  induction L using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty,map_zero,zero_mul]
    simpa using (Brine.fixed 0)
  | @insert i S n ih=>
    simp only [Finset.sum_insert n,map_add,add_mul]
    exact (b _ (Finset.mem_insert_self _ _)).add (ih fun j e=>b j (Finset.mem_insert_of_mem e))

lemma toward_read (p:Study m I q v u) (a:Radius u r) (z:u j≠u i) (W:V ℝ):
    Read (fun s=>W ⬝ᵥ toward m (point q s) i j)
      (pc (W ⬝ᵥ toward m u i j)*factor (turn m r)^2):=by
  obtain ⟨k,h⟩:=segment p a z
  have d:=gap_stroke p i j
  rw [rise_eq a] at d
  have l:=d.onto W
  rw [dotProduct_smul,smul_eq_mul,line_scale] at l
  have e:=((Brine.fixed (m j)).mul (h.pow 3)).mul l
  simp only [toward,dotProduct_smul,smul_eq_mul,map_mul,map_pow]
  have y:=square_scale _ k
  have eq:pc (m j)*((pc ((len (u j-u i))⁻¹) * factor (turn m r))^3)*
      (pc (W ⬝ᵥ (u j-u i)) * Jetty.line 1 (turn m r)) =
      (pc (m j) * (pc ((len (u j-u i))⁻¹))^3 * pc (W ⬝ᵥ (u j-u i)))*factor (turn m r)^2:= by
    linear_combination pc (m j) * (pc ((len (u j-u i))⁻¹))^3 * pc (W ⬝ᵥ (u j-u i)) *
      factor (turn m r)^2*y
  rw [eq] at e
  exact e

lemma remote_read (p:Study m I q v u) (a:Radius u r) (z:j∈cluster u i) (W:V ℝ) :
    Read (fun s=>W ⬝ᵥ remote m u i (point q s) j)
      (pc (W ⬝ᵥ remote m u i u j)*factor (turn m r)^2) := by
  simp only [remote,dotProduct_sum]
  apply sum _ (fun l s=>W ⬝ᵥ toward m (point q s) j l)
  intro k h
  apply toward_read p a
  rw [inside.mp z]
  exact fun e=> Finset.mem_compl.mp h (inside.mpr e)

lemma mean_force (m₀ : ∀ i,0<m i) (u: Row ι ℝ) (i:ι) :
    mean m u i (force m u)=force m u i:=by
  unfold mean
  have e:∑ j∈cluster u i,m j • force m u j = mass m u i • force m u i:=by
    rw [mass,Finset.sum_smul]
    refine Finset.sum_congr rfl fun j a=>?_
    rw [force,force,inside.mp a]
  rw [e,inv_smul_smul₀ (positive m₀ i u).ne']

lemma hit_read (p:Study m I q v u) (a:Radius u r) (W:V ℝ) (o:ι):
    Read (fun s=>W ⬝ᵥ hit m u q o s) (pc (W ⬝ᵥ force m u o)*factor (turn m r)^2):=by
  have t:Read (fun s=>W ⬝ᵥ mean m u o (force m (point q s)))
      (pc (W ⬝ᵥ force m u o)*factor (turn m r)^2):=by
    rw [←mean_force p.run.mass u o]
    simp_rw [external m u o]
    simp only [mean,dotProduct_smul,dotProduct_sum,smul_eq_mul]
    have y:=sum (α:=factor (turn m r)^2) (cluster u o)
      (fun j s=>m j*(W ⬝ᵥ remote m u o (point q s) j))
      (fun j=>m j*(W ⬝ᵥ remote m u o u j))
      (fun j c=>by rw [map_mul,mul_assoc]; exact (Brine.fixed _).mul (remote_read p a c W))
    rw [map_mul,mul_assoc]
    exact (Brine.fixed _).mul y
  refine t.congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s h
  rw [point,force_rescale q m (by positivity),mean_scale,←pow_mul];rfl

lemma second_read (p:Study m I q v u) (a:Radius u r) (o j:ι) (Z W N:V ℝ) :
    Read (trunk m u o j q v Z W N).Q
      (pc ((-turn m r/3)*(W ⬝ᵥ (u j-u o)))*factor (turn m r)^2):=by
  have e:=(hit_read p a W j).sub (hit_read p a W o)
  rw [←sub_mul,←map_sub,←dotProduct_sub,force_diff a,dotProduct_smul,smul_eq_mul] at e
  refine e.congr (Eventually.of_forall fun s=>?_)
  simp only [trunk,Dune.column,Dune.coord,group,hit,dotProduct_smul,smul_eq_mul,dotProduct_sub,mul_sub]

end Reed
