module

public import Oar.Inverse

@[expose] public section
noncomputable section
namespace Oar
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a c : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {o : ι}


lemma plane_limit (s : Separate m I q v u) (h : ∀ᶠ t in atTop,leanOn (q t))
    (r : ¬Straight u) : leanOn u := by
  obtain ⟨o,a,d⟩ : ∃ o a : ι,u a-u o≠0 := by
    by_contra! k
    exact r ⟨![1,0,0],by intro t;simpa using congrFun t 0,fun i j=>⟨0,by rw [k j i,zero_smul]⟩⟩
  obtain ⟨c,w⟩ : ∃ c : ι,(u a-u o) ⨯₃ (u c-u o)≠0 := by
    by_contra! k
    apply r
    refine ⟨u a-u o,d,fun i j=>?_⟩
    apply Tilt.parallel d
    rw [←sub_sub_sub_cancel_right (u i) (u j) (u o),map_sub,k,k,sub_zero]
  let z := (u a-u o) ⨯₃ (u c-u o)
  have same (l : ι) : u l ⬝ᵥ z=u o ⬝ᵥ z :=
    sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans
      (slice_cross (slice_flat s h (pick o a c l))))
  exact ⟨z,w,fun i j=>by rw [sub_dotProduct,same i,same j,sub_self]⟩

/-- Basis of the limiting plane aligned with the observed offsets. -/
structure Axes (u b : Row ι ℝ) (x y z : V ℝ) : Prop where
  normal : z≠0
  plane : ∀ i j,(u i-u j) ⬝ᵥ z=0
  axes : coordinates x y z
  align : aligned u b y z
  unit : x ⬝ᵥ x=1
  unit' : y ⬝ᵥ y=1
  xy : x ⬝ᵥ y=0
  xz : x ⬝ᵥ z=0
  yz : y ⬝ᵥ z=0

lemma horizon (o : ι) (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (r : ¬Straight u) (np : ¬Plane I q) :
    ∃ x y z,Axes u b x y z := by
  obtain ⟨z,a,n⟩ := plane_limit s e r
  obtain ⟨u₀,t,g⟩ := read_offset s l e o r a n
  have c : u₀≠0 := by
    intro zero
    apply np (s.plane l o _ a n ?_)
    intro i j
    simpa [angle,zero,sub_dotProduct] using t i j
  let y := Tilt.unit u₀
  let w := Tilt.unit z
  have j : (len u₀)⁻¹≠0 := (inv_pos.mpr (len_pos c)).ne'
  have orth : w ⬝ᵥ y=0 := by
    simp only [y,w,Tilt.unit,dotProduct_smul,smul_dotProduct,g,smul_zero]
  have f := Sail.axes (unit_one a) (unit_one c) orth (mul_ne_zero j (len_pos a).ne')
  have m' : ((len u₀)⁻¹*len z) • Tilt.unit z=(len u₀)⁻¹ • z := by
    rw [mul_smul,Tilt.unit,smul_smul (len z),mul_inv_cancel₀ (len_pos a).ne',one_smul]
  rw [m'] at f
  refine ⟨_,_,_,smul_ne_zero j a,fun i j=>by simp [dotProduct_smul,n],f,?_,?_,unit_one c,?_,?_,?_⟩
  · intro i j
    simp only [angle,Tilt.unit,dotProduct_smul,smul_eq_mul,←mul_sub]
    exact congrArg _ (t i j)
  · change (w ⨯₃ y) ⬝ᵥ (w ⨯₃ y)=1
    rw [cross_dot_cross,show w ⬝ᵥ w=1 from unit_one a,show y ⬝ᵥ y=1 from unit_one c,
      orth,mul_one,zero_mul,sub_zero]
  · rw [dotProduct_comm,dot_cross_self]
  · rw [←m',dotProduct_smul,dotProduct_comm,dot_self_cross,smul_zero]
  rw [←m',dotProduct_smul,dotProduct_comm,orth,smul_zero]

end Oar
