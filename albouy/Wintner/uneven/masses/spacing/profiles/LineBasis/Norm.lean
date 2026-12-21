module

public import LineBasis.Mode

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam
open LineGuard EqualStep


variable {m : Label→ℝ} {u v l a β δ t p g : ℝ}

lemma first_mode (f : Family m u v l a β δ t p g) (h : Balanced m u v l)
    (e : 4*β^2=1) (j : δ≠0) :
    bend (sites u v) (shape 1 (t/δ)) (gravity m (sites u v))=0 := by
  have k:=(f.adjust (inv_ne_zero j)).low h
  rw [inv_mul_cancel₀ j,←div_eq_inv_mul] at k
  exact (mul_eq_zero.mp k.1).resolve_left (left_ne_zero_of_mul (normalize e j))

lemma shape_scaled (e : 4*β^2=1) (j : δ≠0) :
    shape 1 (t/δ) = β • shape ((β*δ)⁻¹*δ) ((β*δ)⁻¹*t) := by
  have k:=normalize e j
  have b:=left_ne_zero_of_mul k
  funext i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
    simp only [shape,Matrix.cons_val,Pi.smul_apply,smul_eq_mul,mul_zero] <;>
    field_simp

lemma belongs (s : 2<u) (r : u<v) (h : Balanced m u v l)
    (f : Family m u v l a β δ t p g)
    (e : 4*β^2=1) (j : δ≠0) (z : angle m u v (t/δ)≠0) :
    LineSpan.Accepts (mode l s r z).code (a/(β*δ)) (p/δ) ((g/(β*δ))^2) := by
  have k:=normalize e j
  have b:=left_ne_zero_of_mul k
  obtain ⟨J,L,M,N,c⟩:=f.data _ (inv_ne_zero k)
  have y:=Axes.from_ledger (A:=mode l s r z) c e (shape_scaled (t:=t) e j)
  rw [show β*((β*δ)⁻¹*p)=p/δ by field_simp,←div_eq_inv_mul,←div_eq_inv_mul] at y
  exact Axes.applies (mode_fit s r z h (first_mode f h e j)) y (div_ne_zero f.scale k)

end LineBasis
