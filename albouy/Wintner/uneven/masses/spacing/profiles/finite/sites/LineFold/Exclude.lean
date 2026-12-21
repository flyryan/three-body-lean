module

public import LineFold.Vanish

@[expose] public section
namespace LineFold
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries


open LineChart (Frame)
variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67] {G : Frame} {t h : ℝ}

lemma finite_out (n : Near A G) {a x : FieldAt A} (p : Over A t a)
    (q : Over A h x) (z : FitsAll (draft G false t h 1)) : False := by
  have k:=pass z (n.over false p q Over.one)
  rcases finite_chart k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact obstruction n jam0 (by simpa only [Red,map_ofNat,map_neg,map_zero] using p) (by simpa only [Red,map_ofNat,map_neg,map_zero] using q)
      Red.zero (clear_at G G.omit2) (stable_all G false t h) z
  · exact obstruction n jam2 (by simpa only [Red,map_ofNat,map_neg,map_zero] using p) (by simpa only [Red,map_ofNat,map_neg,map_zero] using q)
      n.bit (clear_at G G.omit1) (stable_all G false t h) z
  · exact obstruction n jam4 (by simpa only [Red,map_ofNat,map_neg,map_zero] using p) (by simpa only [Red,map_ofNat,map_neg,map_zero] using q)
      n.tip (clear_at G G.omit0) (stable_all G false t h) z
  exact regular n (by simpa only [Red,map_ofNat,map_neg,map_zero] using p) (by simpa only [Red,map_ofNat,map_neg,map_zero] using q) z

lemma top_out (n : Near A G) {x : FieldAt A} (p : Over A t 0)
    (q : Over A h x) (z : FitsAll (draft G true t h 1)) : False := by
  have k:=pass z (n.over true p q Over.one)
  obtain rfl:=other_chart k
  exact obstruction n jamInf (by simpa only [Red,map_ofNat,map_neg,map_zero] using p) (by simpa only [Red,map_ofNat,map_neg,map_zero] using q)
    Red.zero (clear_top G) (stable_all G true t h) z

lemma outside {A : ValuationSubring ℝ} {x : ℝ} (h : x∉A) : x≠0 ∧ Over A x⁻¹ 0 := by
  have y : x≠0:=fun t=>h (t.symm ▸ A.zero_mem)
  obtain ⟨b,p⟩:=Over.iff.mpr ((A.mem_or_inv_mem x).resolve_left h)
  refine ⟨y,?_⟩
  by_cases z : b=0
  · rwa [z] at p
  exfalso
  apply h
  apply Over.iff.mp
  exact ⟨b⁻¹,(p.inv z).congr (inv_inv _) rfl⟩

/-- All nonzero rescalings of one mass list, normalized to unit
central multiplier before scaling. -/
def ray (G : Frame) (b : Bool) (t h : ℝ) :=
  ∀ r : ℝ,r≠0 → FitsAll (draft G b t (r*h) r)

theorem exclude (n : Near A G) {b : Bool} (w : ray G b t h)
    (a : if b then Over A t 0 else t∈A) : False := by
  by_cases z:h∈A
  · obtain ⟨x,q⟩:=Over.iff.mpr z
    have r:=w 1 one_ne_zero
    rw [one_mul] at r
    cases b
    · obtain ⟨v,p⟩:=Over.iff.mpr (show t∈A from a)
      exact finite_out n p q r
    exact top_out n a q r
  obtain ⟨u,q⟩:=outside z
  have r:=w h⁻¹ (inv_ne_zero u)
  rw [inv_mul_cancel₀ u] at r
  cases b
  · obtain ⟨v,p⟩:=Over.iff.mpr (show t∈A from a)
    exact no_pole v (pass r (n.over false p Over.one q))
  exact both_poles _ (pass r (n.over true a Over.one q))

theorem orientation (a : Chart G) (k : ray G false t h)
    (l : t≠0 → ray G true t⁻¹ h) : False := by
  obtain ⟨A,_,n⟩:=a
  by_cases v:t∈A
  · exact exclude n k v
  obtain ⟨u,q⟩:=outside v
  exact exclude n (l u) q

end

end LineFold
