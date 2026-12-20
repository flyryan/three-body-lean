module

public import Reed.Answer

@[expose] public section
noncomputable section
namespace Moor
open Set Filter Topology Brine Horizon Jetty
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {A B C₀ E F P Q T H : ps} {a b j c h t : ℝ}
variable {f g l z : ℝ→ℝ} {p q : Deck} {i n k m : ℕ}
def seq (f:ℝ→ℝ) : Deck := fun i=>if h:All f then (h i).choose i else 0

def row (f:ℝ→ℝ) (n:ℕ) : ps := PowerSeries.mk fun j=>(seq f (n+3*j)).coeff j

lemma recover (a:All f) (b:Fits f p n) (e:i≤n) : seq f i=p i:=by
  rw [seq,dite_eq_left a]
  exact (a i).choose_spec.1.unique (b.down e) i le_rfl

lemma repr_fits (a:All f) (i:ℕ) : Fits f (seq f) i:=by
  obtain ⟨p,b,e⟩:=a i
  have k:cut (seq f) i=cut p i:=by
    ext t
    exact Finset.sum_congr rfl (fun j h=>by
      rw [recover a b (Nat.lt_succ_iff.mp (Finset.mem_range.mp h))])
  exact ⟨fun j c=>by rw [recover a b c]; exact b.degree j c,by rw [k];exact b.rem⟩

lemma repr_bound (a:All f) (i:ℕ) : 3*(seq f i).natDegree ≤ i :=by
  obtain ⟨p,b,e⟩:=a i
  rw [recover a b le_rfl]
  exact e i le_rfl

lemma row_eq (a:All f) (b:Fits f p n) (e:i+3*k≤n) :
    (p (i+3*k)).coeff k=coef k (row f i):=by
  rw [row,PowerSeries.coeff_mk,recover a b e]

lemma head (a:All f) : Read f (row f 0):=by
  intro n
  refine ⟨_,repr_fits a n,fun i _=>repr_bound a i,fun j _=>?_⟩
  rw [row,PowerSeries.coeff_mk,Nat.zero_add]

lemma row_base (p:Read f A) : row f 0=A := (head p.all).unique p

lemma row_congr (a:All f) (b:f=ᶠ[atTop] g) (i:ℕ) : row f i=row g i :=by
  have r:All g:=((head a).congr b).all
  ext j
  obtain ⟨k,p,_,_⟩:=(head a) (i+3*j)
  have q:Fits g k (i+3*j):=⟨p.degree,p.rem.congr (b.mono fun t h=>by simp only [h])⟩
  rw [←row_eq a p le_rfl,←row_eq r q le_rfl]

end Moor
