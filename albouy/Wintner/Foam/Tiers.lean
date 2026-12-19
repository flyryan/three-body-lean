module

public import Foam.Twice
public import Horizon.Lift
public import Horizon.Twin

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon
variable {p q : Deck} {f g : ℝ → ℝ} {s t u v : ps} {n : ℕ}

/-- Keep the two highest logarithmic degrees in each column. -/
def Layer (f : ℝ → ℝ) (s t : ps) : Prop := ∀ n : ℕ, ∃ p : Deck,
    Fits f p (n+1) ∧ (∀ i≤n+1, (p i).coeff i = PowerSeries.coeff i s) ∧
    (∀ i≤n, (p (i+1)).coeff i = PowerSeries.coeff i t)

namespace Layer

lemma top (h : Layer f s t) : Head f s := by
  intro n
  obtain ⟨p,k,e,_⟩ := h n
  exact ⟨p,k.down (by omega), fun i w => e i (by omega)⟩

lemma exists_layer (h : Head f s) : ∃ t, Layer f s t := by
  choose p k d using h
  refine ⟨PowerSeries.mk (fun i => (p (i+1) (i+1)).coeff i),
    fun n => ⟨_,k (n+1), d (n+1), fun i l => ?_⟩⟩
  rw [PowerSeries.coeff_mk, ((k (n+1)).down (show i+1 ≤ n+1 by omega)).unique (k (i+1)) _ le_rfl]

lemma unique (a : Layer f s t) (b : Layer f u v) : t=v := by
  ext n
  obtain ⟨p,h,_,w⟩ := a n
  obtain ⟨q,k,_,z⟩ := b n
  rw [← w n le_rfl, ← z n le_rfl, h.unique k (n+1) le_rfl]

lemma congr (a : Layer f s t) (h : f =ᶠ[atTop] g) : Layer g s t := by
  intro n
  obtain ⟨p,k,e,w⟩ := a n
  refine ⟨p,⟨k.degree,k.rem.congr ?_⟩,e,w⟩
  filter_upwards [h] with x hx
  simp only [hx]

lemma add (a : Layer f s t) (b : Layer g u v) : Layer (fun x => f x + g x) (s+u) (t+v) := by
  intro n
  obtain ⟨p,k,e,w⟩ := a n
  obtain ⟨q,l,d,z⟩ := b n
  exact ⟨_,k.plus l, fun i h => by rw [coeff_add,map_add,e i h,d i h],
    fun i h => by rw [coeff_add,map_add,w i h,z i h]⟩

lemma sub (a : Layer f s t) (b : Layer g u v) : Layer (fun x => f x - g x) (s-u) (t-v) := by
  intro n
  obtain ⟨p,k,e,w⟩ := a n
  obtain ⟨q,l,d,z⟩ := b n
  exact ⟨_,k.minus l, fun i h => by rw [coeff_sub,map_sub,e i h,d i h],
    fun i h => by rw [coeff_sub,map_sub,w i h,z i h]⟩

lemma fixed (a : ℝ) : Layer (fun _ => a) (pc a) 0 := by
  intro n
  let p : Deck := fun i => if i=0 then C a else 0
  refine ⟨p,⟨fun i _ => ?_,?_⟩,fun i _ => ?_, fun i _ => ?_⟩
  · unfold p; split <;> simp
  · have q (t : ℝ) : cut p (n+1) t = a := by
      rw [cut,Finset.sum_eq_single_of_mem 0 (by simp)]
      · simp [p]
      · intro i _ e
        simp [p,e]
    simp [Tiny,q]
  · simp only [p,PowerSeries.coeff_C]
    split <;> simp_all
  · simp [p]

lemma shift (a : Head f s) : Layer (fun t => f t / t) 0 s := by
  intro n
  obtain ⟨p,h,e⟩ := a n
  refine ⟨_,h.shift,fun i w => ?_,fun i v => e i v⟩
  rcases i with _|i
  · simp [shiftOp]
  rw [map_zero]
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h.degree i (by omega)) (by omega))

end Layer

end Foam
