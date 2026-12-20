module

public import Brine.Cube

@[expose] public section
noncomputable section
namespace Brine
open Set Filter Topology Polynomial Horizon Finset
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {n k l m : ℕ} {a b c : ℝ} {f g h : ℝ → ℝ} {p q : Deck}
variable {A B C₀ : ps}
lemma All.read (a : All f) : ∃ A, Read f A := by
  choose p v h using a
  refine ⟨PowerSeries.mk fun j=>(p (3*j) (3*j)).coeff j,fun n=>⟨_,v n,h n,fun j o=>?_⟩⟩
  rw [PowerSeries.coeff_mk,((v n).down o).unique (v (3*j)) _ le_rfl]

lemma Read.all (a : Read f A) : All f := fun n=>by
  obtain ⟨p,b,h,_⟩:=a n
  exact ⟨p,b,h⟩

lemma Read.unique (a : Read f A) (b : Read f B) : A=B := by
  ext k
  obtain ⟨p,h,_,x⟩:=a (3*k)
  obtain ⟨q,r,_,y⟩:=b (3*k)
  rw [←x k le_rfl,←y k le_rfl,h.unique r _ le_rfl]

lemma Read.lim (a : Read f A) : Tendsto f atTop (𝓝 (PowerSeries.constantCoeff A)) := by
  obtain ⟨p,h,_,x⟩:=a 0
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,←x 0 (by omega)]
  exact h.value

lemma Read.congr (a : Read f A) (e : f =ᶠ[atTop] g) : Read g A := by
  intro n
  obtain ⟨p,h,k,x⟩:=a n
  exact ⟨p,⟨h.degree,h.rem.congr (e.mono fun _ v=>by simp only [v])⟩,k,x⟩

lemma Read.eq (r : Read f A) (s : Read g B) (e : f =ᶠ[atTop] g) : A=B :=
  (r.congr e).unique s

lemma fixed (a : ℝ) : Read (fun _=>a) (pc a) := by
  intro n
  refine ⟨_,const_fit n a,fun i _=>by dsimp only; split <;> simp,fun k _=>?_⟩
  cases k <;> simp [PowerSeries.coeff_C]

lemma Read.add (a : Read f A) (b : Read g B) : Read (fun t=>f t+g t) (A+B) := by
  intro n
  obtain ⟨p,h,l,x⟩:=a n
  obtain ⟨q,r,u,y⟩:=b n
  exact ⟨_,h.plus r,l.plus u,fun k v=>by rw [coeff_add,map_add,x _ v,y _ v]⟩

lemma Read.sub (a : Read f A) (b : Read g B) : Read (fun t=>f t-g t) (A-B) := by
  intro n
  obtain ⟨p,h,l,x⟩:=a n
  obtain ⟨q,r,u,y⟩:=b n
  exact ⟨_,h.minus r,l.minus u,fun k v=>by rw [coeff_sub,map_sub,x _ v,y _ v]⟩

end Brine
