module

public import ThreeBody.SpatialMassProbeSupport

/-! # Two signs at a rational test point decide opposite sides of the boundary -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassProbe
open Rarity.Arc Rarity.Opt Rarity.MassBand
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}

/-- A comparison can succeed using any trial point. Bounds on the position,
the auxiliary weight and the offset are checked separately. -/
def reject {S : Type} [Field S] [LT S] (k m : S) (A B : Opt.Jet S) : Prop :=
  let f : S := 2268*2268
  let g : S := 11616*7082460*f
  let e := A.val/f+m*(B.val/g)
  let dx := A.dx/f+m*(B.dx/g)
  let dy := A.dy/f+m*(B.dy/g)
  4*(100000+100*k^2)*e+(dx+k*dy)^2<0

def allow {S : Type} [Field S] [LT S] (A B C : Opt.Jet S) : Prop :=
  0<A.val ∧ 0<B.val+C.val ∧ 0<B.val-C.val

lemma reject_real (hr : r∈Icc floorLevel (1:ℝ)) (hw : w∈Icc (29/100:ℝ) (36/100))
    (h : Hot t (k*t)) (hm : 0<m)
    (he : reject k m (Opt.Jet.real r w t (k*t) eqn) (Opt.Jet.real r w t (k*t) env)) :
    summit k<r := by
  unfold reject at he
  rw [Opt.Jet.val_real,eqn_value,Opt.Jet.val_real,env_value] at he
  exact outside hr hw h hm he

lemma allow_real (hr : r∈Icc floorLevel (1:ℝ)) (hw : w∈Icc (29/100:ℝ) (36/100))
    (h : Hot t (k*t))
    (he : allow (Opt.Jet.real r w t (k*t) eqn) (Opt.Jet.real r w t (k*t) env)
      (Opt.Jet.real r w t (k*t) Opt.change)) : r<summit k := by
  have hlo := floor_pos.trans_le hr.1
  have hx : r∈Icc (94/100:ℝ) 1 :=
    ⟨(show 94/100≤floorLevel by norm_num [floorLevel]).trans hr.1,hr.2⟩
  unfold allow at he
  obtain ⟨ha,hb,hc⟩ := he
  rw [Opt.Jet.val_real,eqn_value] at ha
  rw [Opt.Jet.val_real,env_value,Opt.Jet.val_real] at hb hc
  have hs : ∀ z : ℝ, 29/100≤z → z≤36/100 → 0≤secondForm r z t (k*t) := by
    intro z hz hu
    refine le_trans ?_ (change_lower (w:=w) (z:=z) h hlo.le
      (by linarith only [hw.1]) (by linarith only [hz]))
    have h₁ := mul_nonneg hb.le (show 0≤1+(z-w) by linarith only [hz,hw.2])
    have h₂ := mul_nonneg hc.le (show 0≤1-(z-w) by linarith only [hu,hw.1])
    linarith only [h₁,h₂]
  obtain ⟨s,h₁,h₂⟩ := improve h hx ha (keep hx h hs)
  exact h₁.trans_le (inside_site h₂).2

end MassProbe
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
