module

public import LineOpen.Lift

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}
variable {m : Vec ℝ} {x y l a b δ t p g s : ℝ}
local notation "X₀" => (sites x y)
local notation "T₀" => (EqualStep.shape 1 t)
local notation "M₀" => (gravity m X₀)
local notation "H₀" => (pair m X₀)

open LineSeries
variable {r : ℝ} {n : ℕ}

def inputs (m : Vec ℝ) (x y l a b t p g s r : ℝ) :=
  (template m (sites x y) (baseEdges (sites x y)) l b t r).change
    (s*a) s (s*(p-r)) ((s*g)^2)

lemma encode (m : Vec ℝ) (x y l a b t p g s r : ℝ) :
    Encodes (inputs m x y l a b t p g s r) m x y l
      (s*a) b (s*1) (s*t) (s*p) ((s*g)^2) := by
  have e : EqualStep.shape (s*1) (s*t) = s • EqualStep.shape 1 t := by
    funext i; fin_cases i <;> simp [EqualStep.shape]
  constructor
  · rfl
  · rw [e]
    exact smul_comm s b (EqualStep.shape 1 t)
  · rw [e]
    change (s*(p-r)) • sites x y + s • (r • sites x y + EqualStep.shape 1 t) =
      (s*p) • sites x y + s • EqualStep.shape 1 t
    module
  · rfl
  · rfl
  · rfl
  · rfl
  · intros; rfl
  · intro n hn hn'
    change LineSeries.rate ℝ n=_
    exact ite_eq_left ⟨hn,hn'⟩
  · intros; rfl
  · intro n hn k _
    change influence ℝ n k=_
    exact ite_eq_left hn

lemma vanishes (c : Family m x y l a b 1 t p g) (r : ℝ) (hs : s≠0) (hn : n≤9) :
    output (inputs m x y l a b t p g s r) n=0 := by
  obtain ⟨J,P,L,N,y⟩:=c.data s hs
  exact (encode ..).zero y hn

theorem Lift.rows (h : Lift W m x y l a b 1 t p g) (u : Known W s)
    (v : Known W r) (hs : s≠0) (hn : n≤9) :
    output (inputs m x y l a b t p g s r) n = 0 := by
  obtain ⟨S,q⟩:=u
  obtain ⟨R,j⟩:=v
  obtain ⟨M,X,Y,L,A,B,D,T,P,G,rm,rx,ry,ke,rl,ra,rb,rd,rt,rp,rg,ok⟩:=h.reps
  have k := pairing (Vals.site rx ry) ke rm rl rb rt j n
  have z := transmit (varied k (q.mul ra) q (q.mul (rp.sub j)) ((q.mul rg).pow 2))
  apply (z.eq W.zero).mpr
  filter_upwards [ok,(rd.eq W.one).mp rfl,nonzero q hs] with i hi e ne
  have h' := hi.2
  rw [e] at h'
  exact vanishes h' _ ne hn

end LineOpen
