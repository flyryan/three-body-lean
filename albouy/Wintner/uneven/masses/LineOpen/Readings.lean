module

public import LineOpen.Branches

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}

/-- Mass ratios in the order of the labels. -/
def ratios (m : Vec ℝ) (i : Fin 3) := m i.succ/m 0

lemma Vals.ratios_at {M : α→Vec ℝ} {m : Vec ℝ} (v : Vals W M m) (i : Fin 3) :
    W.sends (fun a=>ratios (M a) i) (ratios m i) := (v i.succ).div (v 0)

lemma Vals.transfer {M : α→Vec ℝ} {m : Vec ℝ} {u : Fin 3→ℝ}
    (v : Vals W M m) (p : ∀ i,W.sends (fun a=>ratios (M a) i) (u i))
    (h : AlgebraicIndependent ℚ u) : LinePack.FreeRatios m := by
  have k : ratios m=u := funext fun i=>(v.ratios_at i).matches (p i) (fun _=>rfl)
  rw [←k] at h
  exact h

lemma sample_masses (M : α→Vec ℝ) (p : ∀ f ∈ Set.range (fun i j=>M j i),W.present f) :
    ∃ m : Vec ℝ, Vals W M m := by
  choose m h using fun i=>W.value (p _ ⟨i,rfl⟩)
  exact ⟨m,h⟩

/-- A putative exceptional mass list in the velocity order, after the
usual translation and scaling. No convergence data are used below. -/
structure Specimen where
  m : Vec ℝ
  x : ℝ
  y : ℝ
  l : ℝ
  a : ℝ
  b : ℝ
  δ : ℝ
  t : ℝ
  p : ℝ
  g : ℝ
  first : m 0=195
  near : 2<x
  far : x<y
  bal : Balanced m x y l
  paths : Family m x y l a b δ t p g

namespace Specimen

def readings : Set (Specimen→ℝ) :=
  Set.range (fun i j=>j.m i) ∪
  {x,y,l,a,b,δ,t,p,g,(fun j=>√(j.x-2)),(fun j=>√(j.y-j.x)),(fun j=>√(j.b))}

lemma finite : readings.Finite := by
  apply (finite_range _).union
  simp only [Set.finite_insert,Set.finite_singleton]

theorem no_free {W : Window Specimen} (h : ∀ f∈readings, W.present f)
    (u : Fin 3→ℝ) (q : ∀ i,W.sends (fun j=>ratios j.m i) (u i))
    (w : AlgebraicIndependent ℚ u) : False := by
  obtain ⟨μ,hm⟩:=sample_masses m (W:=W) (fun f e=>h f (.inl e))
  have zero := (hm 0).matches (num W 195) first
  have fr := hm.transfer q w
  obtain ⟨X,hx⟩:= W.value (h x (by simp [readings]))
  obtain ⟨Y,hy⟩:= W.value (h y (by simp [readings]))
  have f : 2<X := sub_pos.mp ((hx.sub (num W 2)).positive (h _ (by simp [readings]))
    (fun j=>sub_pos.mpr j.near))
  have k : X<Y := sub_pos.mp ((hy.sub hx).positive (h _ (by simp [readings]))
    (fun j=>sub_pos.mpr j.far))
  obtain ⟨L,hl⟩:= W.value (h l (by simp [readings]))
  have r := Vals.site hx hy
  have edges := r.edges (fun j=>increasing j.near j.far) (increasing f k)
  have c := balance hm r edges hl bal
  have cn := c.centrality f k
  rw [zero] at cn
  have o : ![μ 1/195,μ 2/195,μ 3/195]=ratios μ := by
    funext i
    unfold ratios
    rw [zero]
    fin_cases i <;> rfl
  obtain ⟨V,χ,g₀⟩:=cn.chart (o.symm ▸ (show AlgebraicIndependent ℚ (ratios μ) from fr))
  obtain ⟨A,ha⟩:=W.value (h a (by simp [readings]))
  obtain ⟨B,hb⟩:=W.value (h b (by simp [readings]))
  obtain ⟨D,hd⟩:=W.value (h δ (by simp [readings]))
  obtain ⟨T,ht⟩:=W.value (h t (by simp [readings]))
  obtain ⟨P,hp⟩:=W.value (h p (by simp [readings]))
  obtain ⟨G,hg⟩:=W.value (h g (by simp [readings]))
  have z : D≠0 ∨ T≠0 := by
    by_contra! hz
    obtain ⟨i,i₁,i₂⟩:=(((hd.eq W.zero).mp hz.1).and ((ht.eq W.zero).mp hz.2)).exists
    exact (i.paths.depth.resolve_left (not_not.mpr i₁)) i₂
  have e : Lift W μ X Y L A B D T P G := by
    refine ⟨ha.nz (fun j=>j.paths.scale),
      hb.nonnegative (h _ (by simp [readings])) (fun j=>j.paths.sign),z,?_⟩
    exact ⟨m,x,y,l,a,b,δ,t,p,g,hm,hx,hy,edges,hl,ha,hb,hd,ht,hp,hg,
      Eventually.of_forall fun j=>⟨j.bal,j.paths⟩⟩
  exact LinePack.ruled_out (FieldAt V) (five e c (g₀.spec zero f k))

end Specimen

end LineOpen
