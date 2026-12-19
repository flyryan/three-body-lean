module

public import Reef.Route
public import Foam.Channel

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

/-- Record the full logarithmic expansion in the variables ε=1/t and ξ=log(t)/t. -/
def Read (f : ℝ → ℝ) (A : bk) : Prop := ∀ n, ∃ p, Fits f p n ∧
  ∀ j k : ℕ, j+k≤n → (p (j+k)).coeff k = atₚ k (atₑ j A)

variable {f g : ℝ → ℝ} {A B : bk} {s t : ps}
namespace Read

lemma of_full (h : Full f) : ∃ A, Read f A := by
  choose p v using h
  refine ⟨PowerSeries.mk fun j => PowerSeries.mk fun k => (p (j+k) (j+k)).coeff k,
    fun n => ⟨_,v n,fun j k o => ?_⟩⟩
  rw [PowerSeries.coeff_mk,PowerSeries.coeff_mk,((v n).down o).unique (v (j+k)) _ le_rfl]

lemma full (h : Read f A) : Full f := fun n => by
  obtain ⟨p,i,_⟩ := h n;exact ⟨_,i⟩

lemma coeff (h : Read f A) {n : ℕ} {p : Deck} (i : Fits f p n) {j k : ℕ}
    (l : j+k≤n) : (p (j+k)).coeff k = atₚ k (atₑ j A) := by
  obtain ⟨q,v,r⟩ := h n
  rw [i.unique v _ l,r _ _ l]

lemma unique (h : Read f A) (k : Read f B) : A=B := by
  ext j l
  obtain ⟨_,v,_⟩ := h (j+l)
  rw [←h.coeff v le_rfl,←k.coeff v le_rfl]

lemma layer (h : Read f A) : Layer f (atₑ 0 A) (atₑ 1 A) := by
  intro n
  obtain ⟨p,k,v⟩ := h (n+1)
  refine ⟨p,k,fun i l => ?_,fun i l => ?_⟩
  · simpa using v 0 i (by omega)
  · rw [add_comm]
    exact v 1 i (by omega)

lemma head (h : Read f A) : Head f (atₑ 0 A) := h.layer.top
lemma start (h : Read f A) (e : Head f s) : atₑ 0 A=s := h.head.unique e
lemma next (h : Read f A) (e : Layer f s t) : atₑ 1 A=t := h.layer.unique e

lemma congr (h : Read f A) (i : f =ᶠ[atTop] g) : Read g A := by
  intro n
  obtain ⟨p,v,k⟩ := h n
  refine ⟨_,v.change ?_,k⟩
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
  filter_upwards [i] with x e
  simp [e]

lemma add (h : Read f A) (i : Read g B) : Read (fun x => f x+g x) (A+B) := by
  intro n
  obtain ⟨_,p,k⟩ := h n
  obtain ⟨_,q,l⟩ := i n
  exact ⟨_,p.plus q,fun j a z => by rw [coeff_add,map_add,map_add,k j a z,l j a z]⟩

lemma sub (h : Read f A) (i : Read g B) : Read (fun x => f x-g x) (A-B) := by
  intro n
  obtain ⟨_,p,k⟩ := h n
  obtain ⟨_,q,l⟩ := i n
  exact ⟨_,p.minus q,fun j a z => by rw [coeff_sub,map_sub,map_sub,k j a z,l j a z]⟩

lemma fixed (a : ℝ) : Read (fun _ => a) (bc (pc a)) := by
  intro n
  let p : Deck := fun i => if i=0 then C a else 0
  refine ⟨p,⟨fun i _ => ?_,?_⟩,fun j k _ => ?_⟩
  · unfold p; split <;> simp
  · have q (t : ℝ) : cut p n t = a := by
      rw [cut,Finset.sum_eq_single_of_mem 0 (by simp)]
      · simp [p]
      · intro i _ e
        simp [p,e]
    simp [Tiny,q]
  · cases j <;> cases k <;> simp [p,PowerSeries.coeff_C]

lemma nil : Read (fun _ => 0) 0 := by simpa using fixed 0
lemma one : Read (fun _ => 1) 1 := by simpa using fixed 1

lemma eq (h : Read f A) (i : Read g B) (e : f =ᶠ[atTop] g) : A=B :=
  (h.congr e).unique i

end Read

end Tide
