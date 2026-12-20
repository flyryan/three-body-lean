import FastSeedDate

/-! A nonzero test on the product survives specialization to one common motion and some launch date. -/
namespace Three.FastSeed
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead MvPolynomial
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}

theorem change_date (u : m.Persists S) (e : m.CartesianMotion I p v)
    (h : (0:ℝ) ∈ I) (a : (p 0,v 0) ∈ S)
    (y : Full S (Sampled.times I 0 (shift b)) (Sampled.readings p v 0 (shift b)))
    {W : Code (n+1)}
    (j : ∀ z ∈ S, Sampled.holds m b (blank (n+1) W) z) :
    Vanishes S (pin (p 0,v 0) W) := by
  have o := Sampled.times_open (s:=0) (c:=shift b) e.op
  have pr : ContinuousAt (fun t : ℝ => -(b 0 * t)) 0 := by fun_prop
  have q : ∀ᶠ t in 𝓝 (0:ℝ), -(b 0*t) ∈ I := pr (e.op.mem_nhds (by simpa using h))
  obtain ⟨l,r,d,f⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (o.mem_nhds (Sampled.zero_mem h _)) q)
  have k := sample e (fun _ t => u e h t a) 0 (shift b)
  have v₀ := (small k o (Sampled.times_interval e.interval) y d (fun _ t => (f t).1)).2
  apply v₀.covers
  intro t t'
  have i : -(b 0*t) ∈ I := (f t').2
  have m' := (Sampled.criterion e i).mp (j _ (u e h i a)) t (at_launch (f t').1 h)
  rw [Sampled.watch,erase_at,reindex] at m'
  rwa [pin_read]

theorem hit (H : Region m S) (u : m.Persists S) (j : Room S)
    (y : Generic m S (shift b)) {W : Code (n+1)} (w : ¬Vanishes S W) :
    ∃ z ∈ S, ¬Sampled.holds m b (blank (n+1) W) z := by
  by_contra! hs
  obtain ⟨z,e,q,k,d⟩ := FastHead.split w
  have v : FastGrid.head q W ∉ equationsOf S := by
    intro i
    exact d (by rw [←head_read (H.valid z e)]; exact i _ ⟨z,e,rfl⟩)
  obtain ⟨a,f,g,r⟩ := choose j y v
  obtain ⟨I,p,v,h,x,o,_⟩ := local_run H u f
  have i : (p 0,v 0) ∈ S := x.symm ▸ f
  have b := change_date u o h i (g o h x) hs q k
  rw [pin_read,x,←head_read (H.valid _ f)] at b
  exact r b

end
end Three.FastSeed
