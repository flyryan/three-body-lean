module

public import LineOpen.Pivot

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
variable {A : ValuationSubring ℝ}
open LineSeries IsLocalRing

lemma norm (W : Window α) (A : ValuationSubring ℝ) (a p g : ℝ) (ha : Known W a) (hp : Known W p) (hg : Known W g) :
    ∃ x e u z : A, PlaceScale A a p g x e u z ∧ Known W (A.subtype e) := by
  obtain ⟨s,hn,ks,r,h,i,v⟩:=normalize_known W A ![a,1,p,g]
    (by intro j;fin_cases j;exact ha;exact Known.one W;exact hp;exact hg) ⟨1,one_ne_zero⟩
  obtain ⟨x,hx,rx⟩:Over A (s*a) (r 0):=h 0
  obtain ⟨e,he,re⟩:Over A (s*1) (r 1):=h 1
  obtain ⟨u,hu,ru⟩:Over A (s*p) (r 2):=h 2
  obtain ⟨z,hz,rz⟩:Over A ((s*g)^2) (r 3^2):=(h 3).pow 2
  rw [mul_one] at he
  subst s
  refine ⟨x,e,u,z,⟨fun q=>hn (by rw [q,map_zero]),hx,hu,hz,?_⟩,ks⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  rw [rx] at h₁
  rw [re] at h₂
  rw [ru] at h₃
  rw [rz] at h₄
  have b : r 3=0 := Classical.byContradiction (fun h=>pow_ne_zero 2 h h₄)
  have q : r i=0 := by fin_cases i <;> assumption
  exact zero_ne_one (q.symm.trans v)

variable {u v w z : A} {r : ℝ} {d : Seed A}

lemma vanish (h : d.map A.subtype=template m X₀ (baseEdges X₀) l b t r)
    (w₁ : PlaceScale A a (p-r) g u v w z) (c : Lift W m x y l a b 1 t p g)
    (k : Known W (A.subtype v)) (j : Known W r) {n : ℕ} (hn : n≤9) :
    output (d.change u v w z) n=0 := by
  apply embedding A
  rw [map_output,map_zero,Seed.change_map,h,w₁.scale,w₁.pitch,w₁.trans]
  exact c.rows k j (fun e=>w₁.fixed (embedding A (e.trans (map_zero _).symm))) hn

end LineOpen
