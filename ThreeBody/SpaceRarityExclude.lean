module

public import ThreeBody.SpaceRarityRational
public import ThreeBody.SpaceRarityCancel

/-! # Eliminating a rational mass ratio by passage to one residue field -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open IsLocalRing
namespace Place

/-- Obstructions on the two lines at infinity, the exceptional corner, and
the affine strip with rational offset. The last row checks the equation
after cancellation, which extends over a stationary root with t = 0. -/
structure Excludes {K : Type} [Field K] (b : Branch) (k : K) (p : ℕ) : Prop where
  line : ∀ y : K, ¬ Meets b k 0 1 y 1
  corner : ¬ Meets b k 0 1 1 0
  edge : ∀ t : K, ¬ Meets b k 1 t 1 0
  strip : ∀ j : ℕ, j<p → ∀ t : K, Meets b k 1 t (j:K) 1 → b=.still ∧ t=0
  extra : b=.still → ∀ r : K, Meets .still k 1 0 r 1 →
    25*r^2*(head k (wide k 1 0 r 1) (det k 1 0))^2 ≠ 0

variable {V : ValuationSubring ℝ} {b : Branch} {k t r : ℝ}

lemma Source.inside (h : Source b k t r) {u x s y z : V} (hk : (u:ℝ)=k)
    (hs : (s:ℝ)=(x:ℝ)*t) (hy : (y:ℝ)=(x:ℝ)*z*r) :
    Meets b u x s y z := by
  apply Meets.back V.toSubring.subtype (fun _ _ h => Subtype.ext h)
  change Meets b (u:ℝ) x s y z
  rw [hk,hs,hy]
  exact h.all _ _

variable {p a : ℕ} {u : V}

lemma Source.time_mem (h : Source b k t r) (hk : (u:ℝ)=k)
    (e : Excludes b (residue V u) p) : t∈V := by
  by_contra ht
  obtain ⟨x,hx,hx₀⟩ := invert ht
  have hs : ((1:V):ℝ)=(x:ℝ)*t := by rw [hx,inv_mul_cancel₀ h.positive.ne']; rfl
  by_cases hr : (x:ℝ)*r∈V
  · let y : V := ⟨_,hr⟩
    have he : (y:ℝ)=(x:ℝ)*((1:V):ℝ)*r := by
      change _ = (x:ℝ)*1*r
      rw [mul_one]
    have hm := (h.inside hk hs he).map (residue V)
    rw [hx₀,map_one] at hm
    exact e.line _ hm
  obtain ⟨z,hz,hz₀⟩ := invert hr
  have hn : (x:ℝ)*r ≠ 0 := by
    intro he
    exact hr (by rw [he]; exact zero_mem _)
  have he : ((1:V):ℝ)=(x:ℝ)*z*r := by
    change 1 = _
    rw [mul_right_comm,hz,mul_inv_cancel₀ hn]
  have hm := (h.inside hk hs he).map (residue V)
  rw [hx₀,map_one,hz₀] at hm
  exact e.corner hm

lemma Source.ratio_mem (h : Source b k t r) (hk : (u:ℝ)=k)
    (e : Excludes b (residue V u) p) : r∈V := by
  let s : V := ⟨_,h.time_mem hk e⟩
  have hs : (s:ℝ)=((1:V):ℝ)*t := (one_mul t).symm
  by_contra hr
  obtain ⟨z,hz,hz₀⟩ := invert hr
  have hn : r≠0 := fun he => hr (by rw [he]; exact zero_mem _)
  have he : ((1:V):ℝ)=((1:V):ℝ)*z*r := by
    change 1 = 1*(z:ℝ)*r
    rw [one_mul,hz,inv_mul_cancel₀ hn]
  have hm := (h.inside hk hs he).map (residue V)
  rw [map_one,hz₀] at hm
  exact e.edge _ hm

lemma discarded {s y : V} (h : Meets .still u 1 s y 1)
    (hs : s≠0) (hz : residue V s=0) :
    25*(residue V y)^2*(head (residue V u) (wide (residue V u) 1 0 (residue V y) 1)
      (det (residue V u) 1 0))^2=0 := by
  obtain ⟨m,n,he⟩ := saturate hs h
  have hq := congrArg (residue V) he
  simpa only [map_head,map_wide,map_det,map_mul,map_sub,map_add,map_pow,map_ofNat,
    map_one,hz,zero_mul,add_zero,mul_zero,zero_pow (by decide : (2:ℕ)≠0)] using hq

/-- No rational offset can produce a physical source if the corresponding
residue classes, including the nonintegral cases, have been eliminated. -/
theorem Source.exclude (h : Source b k t r) {q : ℚ} (hq : r=q)
    (hk : Class p a k) (hp : p.Prime)
    (cert : ∀ {K : Type} [Field K] [CharP K p], Excludes b (a:K) p) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨V,hv⟩ := exists_above hp
  obtain ⟨u,hu,ha⟩ := pin (V:=V) hk
  have e : Excludes b (residue V u) p := by rw [ha]; exact cert
  let s : V := ⟨_,h.time_mem hu e⟩
  let y : V := ⟨_,h.ratio_mem hu e⟩
  have hs : (s:ℝ)=((1:V):ℝ)*t := (one_mul t).symm
  have hy : (y:ℝ)=((1:V):ℝ)*((1:V):ℝ)*r := by
    change r = 1*1*r
    rw [one_mul,one_mul]
  have hm := h.inside hu hs hy
  have hl := hm.map (residue V)
  rw [map_one] at hl
  obtain ⟨j,hj,he⟩ := finite (p:=p) y hq
  obtain ⟨rfl,hz⟩ := e.strip j hj _ (he ▸ hl)
  have hne : s≠0 := fun hc => h.positive.ne' (congrArg Subtype.val hc)
  rw [hz] at hl
  exact e.extra rfl _ hl (discarded hm hne hz)

end Place

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
