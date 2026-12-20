module

public import LineOpen.Avoid

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}
open LinePack Tilt Beam Horizon
variable {m : Label→ℝ} {q v : ℝ→Row Label ℝ} {u : Row Label ℝ} {I : Set ℝ}
  {x y G : ℝ}

lemma Safe.scale (h : Safe m) (n : G≠0) : Safe (fun i=>G*m i) := by
  refine ⟨fun _ _ e=>h.1 (mul_left_cancel₀ n e),?_⟩
  intro π r
  have d : ratios ((fun i=>G*m i) ∘ π)=ratios (m ∘ π) := by
    funext i
    exact mul_div_mul_left _ _ n
  rw [d]
  exact h.2 π r

theorem ordered_fixed (s : Separate m I q v u) (r : InOrder u x y)
    (h : 2<x) (k : x<y) (flat : ∀ᶠ t in atTop,leanOn (q t))
    (hm : Function.Injective m) (d : ∀ c : Specimen,ratios c.m≠ratios m) : Plane I q := by
  by_contra np
  by_cases ind : Beam.Independent m u
  · have b:=Beam.classification (m:=m) (by decide) zero_lt_one
      (by simpa only [one_mul] using s) flat np (r.straight s.away)
      (by simpa only [one_mul] using ind)
    obtain ⟨π,f,_,p,_⟩:=b.symmetry s.run.mass
    exact f (Equiv.ext (fun i=>hm (p i)))
  obtain ⟨ν,z,hc⟩:=r.central h k s ind
  obtain ⟨σ,a,β,δ,t,p,g,y₀,c⟩:=oriented hc r flat np
  let next : Specimen := ⟨mass m,x,y,LineGuard.rate m ν σ,a,β,δ,t,p,g,
    mass_zero (s.run.mass 0),h,k,y₀,c⟩
  apply d next
  funext i
  exact div_div_div_cancel_right₀ (show LineGuard.factor m≠0 from
    div_ne_zero (s.run.mass 0).ne' (by norm_num)) (m i.succ) (m 0)

theorem Safe.fixed (w : Safe m) (s : Separate m I q v u) (h : Straight u)
    (flat : ∀ᶠ t in atTop,leanOn (q t)) : Plane I q := by
  obtain ⟨π,x,y,a,b,r⟩:=straighten s.away h
  have p : ∀ᶠ t in atTop,leanOn (q t ∘ π) := by
    filter_upwards [flat] with t ht
    obtain ⟨n,k,j⟩:=ht
    exact ⟨n,k,fun i j'=>j (π i) (π j')⟩
  obtain ⟨n,k,c⟩:=ordered_fixed (Oar.transfer π s) r a b p
    (w.1.comp π.injective) (w.2 π)
  refine ⟨n,k,?_⟩
  intro t ht i j
  simpa using c t ht (π.symm i) (π.symm j)

end LineOpen
