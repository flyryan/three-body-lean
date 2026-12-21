module

public import LineZero.Modes
public import LineZero.Rates

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}
open EqualStep LineBasis

open LinePencil
local notation "X₀" => (sites u v)
local notation "M₀" => (gravity m X₀)
local notation "H₀" => (pair m X₀)

private lemma once {a b c d i j i' j' D E τ ρ : ℝ}
    (h : Balanced m u v l)
    (z : Choice m X₀ (shape 1 t) a b i j D τ)
    (w : Choice m X₀ (shape 1 s) c d i' j' E ρ)
    (f : t≠s) : False := by
  have x : D=E:=z.x1.symm.trans w.x1
  subst E
  have y := mul_left_cancel₀ z.hd.ne' (z.x2.symm.trans w.x2)
  have r : a=c:=by linarith
  subst c
  have q := mul_left_cancel₀ z.hd.ne' (z.x3.symm.trans w.x3)
  have g : b=d:=by linarith
  subst d
  have v₀ : contracts m X₀ (2*(l/2)):=by rw [show 2*(l/2)=l by ring];exact contracted h
  obtain ⟨α,δ,z'⟩:=LineBridge.units z v₀
  obtain ⟨β,ε,w'⟩:=LineBridge.units w v₀
  apply independent (u:=u) (v:=v) f
  rw [ordinates z' rfl rfl,ordinates w' rfl rfl,bracket_scale₂,bracket_scale₃,swapped',
    mul_zero,mul_zero]

lemma canonical (a : 2<u) (b : u<v) (d : 2≤v-u) (p : ∀ i,0<m i)
    (np : ¬LineCensus.PairedOrder m)
    (h : Balanced m u v l) (e : admits m u v t)
    (q : bracket X₀ (shape 1 t) (H₀ (shape 1 t) (shape 1 t))=0) :
    ∃ b c i j D τ, Choice m X₀ (shape 1 t) b c i j D τ := by
  have y : angle m u v t=0:=(same_angle ..).trans q
  exact (ordered_flat a b p h d e y).resolve_left np

lemma no_second (a : 2<u) (b : u<v) (d : 2≤v-u) (p : ∀ i,0<m i)
    (np : ¬LineCensus.PairedOrder m)
    (h : Balanced m u v l) (e : admits m u v t) (g : admits m u v s) (f : t≠s)
    (q : bracket X₀ (shape 1 t) (H₀ (shape 1 t) (shape 1 t))=0) :
    LineGuard.obstruction X₀ (shape 1 s) M₀ H₀ l≠0 := by
  obtain ⟨b₁,c₁,i,j,D,τ,z⟩:=canonical a b d p np h e q
  obtain ⟨n,x,h₁⟩:=eigen e
  obtain ⟨k,y,h₂⟩:=eigen g
  intro r
  rcases either_zero rfl rfl rfl (independent (Ne.symm f)) h.grav h₂ h₁ r with u₁|u₂
  · linarith [dominates z rfl rfl rfl (contracted h) (independent f) h₁ h₂]
  obtain ⟨_,_,_,_,_,_,w⟩:=canonical a b d p np h g u₂
  exact once h z w f

theorem nontrivial (a : 2<u) (b : u<v) (d : 2≤v-u) (p : ∀ i,0<m i)
    (np : ¬LineCensus.PairedOrder m) (h : Balanced m u v l) :
    ∃ t, LineGuard.obstruction X₀ (shape 1 t) M₀ H₀ l≠0 := by
  obtain ⟨t,s,f,e,g⟩:=two_roots p a b h
  obtain ⟨n,x,h₁⟩:=eigen e
  obtain ⟨k,y,h₂⟩:=eigen g
  by_contra! w
  rcases either_zero rfl rfl rfl (independent f) h.grav h₁ h₂ (w _) with i|i
  · rcases either_zero rfl rfl rfl (independent (Ne.symm f)) h.grav h₂ h₁ (w _) with j|j
    · exact different (p 3) a b f h₁ h₂ (by linarith)
    exact no_second a b d p np h g e (Ne.symm f) j (w _)
  exact no_second a b d p np h e g f i (w _)

end LineZero
