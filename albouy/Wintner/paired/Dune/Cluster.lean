module

public import Dune.Planar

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
variable {X₁ X₂ X₃:Quay.Path}
def Pattern (x y:V ℝ) (m n:ℝ) (Z:V ℝ) :=
  len x=len y ∧ (len x=len (y-x) ∨ m=n ∧
    (y=(2*(Z ⬝ᵥ x)) • Z-x ∨ y=x-(2*(Z ⬝ᵥ x)) • Z))

omit [Fintype ι] in
lemma Photo.verdict (r:Photo Z W N X Y)
    (m n b j t c:ℝ) (P Q:V ℝ)
    (d:Stern.Fan c (len (Y-X)) j t b (piece Z W m X P) (piece Z W n Y Q)) :
    Pattern X Y m n Z := by
  obtain ⟨a,e⟩:=d.diagram
  refine ⟨a,?_⟩
  rcases e with h|⟨h,_,v⟩
  · exact .inl h
  right;refine ⟨h,?_⟩
  have x:=r.toView.horizontal r.one
  have y:=r.toView.horizontal r.two
  simp only [piece] at v
  rcases v with ⟨p,q⟩|⟨p,q⟩
  · left
    rw [p,q] at x
    rw [y,show (2*(Z ⬝ᵥ X)) • Z = (Z ⬝ᵥ Y) • Z+(Z ⬝ᵥ Y) • Z by rw [p,two_mul,add_smul]]
    rw [neg_smul] at x;rw [x];abel
  · right
    rw [p,q,neg_smul] at x
    rw [y,p,mul_neg,neg_smul,two_mul,add_smul,x];abel

theorem phase (g:Quad u o i j k) (p:Study m I q v u)
    (w:StudyView m u o i q v Z W N A) (r:Photo Z W N (u j-u o) (u k-u o))
    (h:Compatible m u Z) : Pattern (u j-u o) (u k-u o) (m j) (m k) Z := by
  obtain ⟨b,d,c,l,f⟩:=g.lens p.run.mass r h
  let X₁:=trunk m u o j q v Z W N
  let X₂:=trunk m u o k q v Z W N
  have chart : Quay.Chart X₁ X₂ (stamp m u o j Z W) (stamp m u o k Z W) b d c :=
    ⟨column_read p o j Z W N,column_read p o k Z W N,l,f,r.base⟩
  have v₁ : Quay.Frame X₁ X₂ :=
    ⟨column_drive (p.toExterior.group_arc o j) _ _ _,
      column_drive (p.toExterior.group_arc o k) _ _ _,chart.valid⟩
  have n:=g.plane r.one r.two
  have a:=g.influence m Z W
  have z:=g.swap.influence m Z W
  rw [len_sub (u j) (u k)] at z
  have y:=len_pos r.end_ne
  rw [sub_sub_sub_cancel_right] at y
  have t:=chart.fan (physical p w g rfl rfl v₁) (assembled g p w n l f)
    (source_safe g p w n) (source_safe g.swap p w n) (add_pos (p.run.mass o) (p.run.mass i))
    y a z
  apply r.verdict _ _ c b d (m o+m i) (rise m u o j) (rise m u o k)
  rw [sub_sub_sub_cancel_right]
  exact t

end Dune
