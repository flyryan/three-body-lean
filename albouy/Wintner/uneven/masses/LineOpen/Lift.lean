module

public import LineOpen.Signals
public import LineOpen.Seed

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}
variable {m : Vec ℝ} {x y l a b δ t p g s : ℝ}
local notation "X₀" => (sites x y)
local notation "T₀" => (EqualStep.shape δ t)
local notation "M₀" => (gravity m X₀)
local notation "H₀" => (pair m X₀)

def Known (W : Window α) (a : ℝ) := ∃ f, W.sends f a

namespace Known
lemma zero (W : Window α) : Known W 0 := ⟨_,W.zero⟩
lemma one (W : Window α) : Known W 1 := ⟨_,W.one⟩
lemma inv (h : Known W a) : Known W a⁻¹ := by
  obtain ⟨_,i⟩:=h
  exact ⟨_,i.inv⟩

lemma mul (h : Known W a) (k : Known W b) : Known W (a*b) := by
  obtain ⟨_,i⟩:=h
  obtain ⟨_,j⟩:=k
  exact ⟨_,i.mul j⟩

lemma sub (h : Known W a) (k : Known W b) : Known W (a-b) := by
  obtain ⟨_,i⟩:=h
  obtain ⟨_,j⟩:=k
  exact ⟨_,i.sub j⟩
end Known

/-- A real parameter list with representatives in a common window.
The assumption on formal series is only on the input side. -/
structure Lift (W : Window α) (m : Vec ℝ) (x y l a b δ t p g : ℝ) : Prop where
  scale : a ≠ 0
  sign : 0 ≤ b
  depth : δ ≠ 0 ∨ t ≠ 0
  reps : ∃ (M : α→Vec ℝ) (X Y L A B D T P G : α→ℝ),
    Vals W M m ∧ W.sends X x ∧ W.sends Y y ∧ Edges W (fun i=>sites (X i) (Y i)) (sites x y) ∧
    W.sends L l ∧ W.sends A a ∧ W.sends B b ∧ W.sends D δ ∧ W.sends T t ∧
    W.sends P p ∧ W.sends G g ∧
    ∀ᶠ i in W.along.toFilter, Balanced (M i) (X i) (Y i) (L i) ∧
      Family (M i) (X i) (Y i) (L i) (A i) (B i) (D i) (T i) (P i) (G i)

namespace Lift

lemma known (h : Lift W m x y l a b δ t p g) :
    Known W a ∧ Known W δ ∧ Known W t ∧ Known W p ∧ Known W g := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,u,_,v,w,k,r,_⟩:=h.reps
  exact ⟨⟨_,u⟩,⟨_,v⟩,⟨_,w⟩,⟨_,k⟩,⟨_,r⟩⟩

lemma adjust (h : Lift W m x y l a b δ t p g) (d : Known W s) (n : s≠0) :
    Lift W m x y l (s*a) b (s*δ) (s*t) (s*p) (s*g) where
  scale := mul_ne_zero n h.scale
  sign := h.sign
  depth := h.depth.imp (mul_ne_zero n) (mul_ne_zero n)
  reps := by
    obtain ⟨S,q⟩:=d
    obtain ⟨M,X,Y,L,A,B,D,T,P,G,rm,rx,ry,ke,rl,ra,rb,rd,rt,rp,rg,ok⟩:=h.reps
    refine ⟨M,X,Y,L,_,B,_,_,_,_,rm,rx,ry,ke,rl,q.mul ra,rb,q.mul rd,q.mul rt,q.mul rp,q.mul rg,?_⟩
    filter_upwards [ok,nonzero q n] with i hi hn
    exact ⟨hi.1,hi.2.adjust hn⟩

theorem low (h : Lift W m x y l a b δ t p g) :
    b*bend X₀ T₀ M₀=0 ∧
    (1-4*b^2)*knot X₀ T₀ H₀+p*bend X₀ T₀ M₀/4=0 ∧
    (b=0 → obstruction X₀ T₀ M₀ H₀ l=0) := by
  obtain ⟨M,X,Y,L,A,B,D,T,P,G,rm,rx,ry,ke,rl,ra,rb,rd,rt,rp,rg,ok⟩:=h.reps
  have z := Vals.site rx ry
  have q := Vals.shape rd rt
  have u := ke.bent z rm q
  have v := ke.cubic z rm q
  have j := ((W.one.sub ((num W 4).mul (rb.pow 2))).mul v).add ((rp.mul u).div (num W 4))
  refine ⟨((rb.mul u).eq W.zero).mpr ?_,(j.eq W.zero).mpr ?_,fun hb=>
    ((ke.obstruct z rm q rl).eq W.zero).mpr ?_⟩
  · exact ok.mono fun _ hi=>(hi.2.low hi.1).1
  · exact ok.mono fun _ hi=>(hi.2.low hi.1).2.1
  · filter_upwards [ok,(rb.eq W.zero).mp hb] with i hi ee
    exact (hi.2.low hi.1).2.2 ee

end Lift

end LineOpen
