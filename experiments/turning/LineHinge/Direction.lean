module

public import LineHinge.Exclude
public import LineAdapt.Physical

@[expose] public section
namespace LineHinge
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries

open Four Tilt Horizon Beam Strait Filter Topology Set EqualStep LineFold
open LineChart (Frame)
open LineChart.Frame (partner turned)

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67] {G : Frame}
  {m : Label→ℝ} {l a p g t δ : ℝ}

lemma after (n : Close A G) (e : t≠0) (z : Over A (δ/t) 0) :
    turned G.u δ t≠0 ∧ partner G.u δ t / turned G.u δ t ∈ A := by
  have u : Over A G.u 4 := by simpa only [Nat.cast_ofNat] using n.x.value 4 (by decide)
  have l₂ : Over A 2 2 := by simpa only [Nat.cast_ofNat] using Over.nat (A:=A) 2
  have k : (4:FieldAt A)-2-4*0≠0 := by
    have nr : (2:FieldAt A)≠0 := by
      have y : prime (FieldAt A) 2 ≠ 0 := (map_ne_zero _).mpr (by decide)
      simpa only [map_ofNat] using y
    convert nr using 1; ring
  have m₂:= (u.sub l₂).sub (u.mul z)
  have r:= (u.sub ((u.add l₂).mul z)).div m₂ k
  have j : G.u-2-G.u*(δ/t)=((G.u-2)*t-G.u*δ)/t:=by field_simp
  constructor
  · intro y
    unfold turned at y
    apply k
    apply Over.eq m₂ Over.zero
    rw [j,show (G.u-2)*t-G.u*δ=0 by linarith,zero_div]
  apply Over.iff.mp
  unfold partner turned
  rw [div_div_div_cancel_right₀ (show (2:ℝ)≠0 by norm_num)]
  rw [show G.u-(G.u+2)*(δ/t)=(G.u*t-(G.u+2)*δ)/t by field_simp,
    j,div_div_div_cancel_right₀ e] at r
  exact ⟨_,r⟩

theorem choose (n : Close A G) (d : δ≠0 ∨ t≠0) :
    (δ≠0 ∧ t/δ∈A) ∨ (turned G.u δ t≠0 ∧ partner G.u δ t / turned G.u δ t ∈ A) := by
  by_cases h:δ=0
  · refine .inr (after n (d.resolve_left (not_not.mpr h)) ?_)
    rw [h,zero_div]
    exact Over.zero
  by_cases x:t/δ∈A
  · exact .inl ⟨h,x⟩
  obtain ⟨u,w⟩:=outside x
  exact .inr (after n (fun i=>u (by rw [i,zero_div])) (by simpa only [inv_div] using w))

lemma horizontal (n : Close A G) (d : G.v=G.u+2) (x : t∈A)
    (h : Balanced m G.u G.v l) (q : l≠0)
    (f : Family m G.u G.v l a 0 1 t p g)
    (e : bend G.X (arm false t) (gravity m G.X)≠0) : False := by
  obtain ⟨w,v⟩:=G.recover h
  let S : LineAdapt.Site:=⟨G,m,l,false,t⟩
  have u : S.From a 1 p g := by
    unfold LineAdapt.Site.From
    rw [one_mul,one_mul]
    exact f
  exact forbid n d (LineAdapt.Site.rays (S:=S) h u e q v) x

end

end LineHinge
