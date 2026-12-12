module

public import ThreeBody.DurationEstimates

/-! # Direct launches prescribed by energy or dilation and multiplicity at negative energy -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}


open Variational
variable {p q : E} {Z : ℕ → Path E} {M : ℝ}


variable {R : ℝ → Path E}


def launchEnergy (D : Euler ι) (p q : E) (v : E × E) :=
  (‖v.1‖^2+‖v.2‖^2)/2 - D.V p q

def dilation (p q : E) (v : E × E) := -(⟪p,v.1⟫+⟪q,v.2⟫)

lemma launch_values (hx : P.x T = p) (hy : P.y T = q) :
    launchEnergy D p q (-P.v T,-P.w T) = P.h D T ∧
    dilation p q (-P.v T,-P.w T) = P.radial T := by
  simp [launchEnergy,dilation,Path.h,Path.energy2,Path.radial,hx,hy,add_comm]

variable [Nonempty ι]

lemma DirectLaunch.time_injective {v : E × E}
    (H : DirectLaunch D p q T v) (G : DirectLaunch D p q S v) : T = S := by
  obtain ⟨P,H,hx,hy,rfl⟩ := H
  obtain ⟨Q,G,h1,h2,hv⟩ := G
  obtain ⟨ha,hb⟩ := launch_values (D := D) hx hy
  rw [hv] at ha hb
  obtain ⟨hc,hd⟩ := launch_values (D := D) h1 h2
  exact (H.pair_unique G (h1.trans hx.symm) (h2.trans hy.symm) (hd.symm.trans hb)
    (hc.symm.trans ha)).1

lemma DirectLaunch.measure_unique {v w : E × E}
    (H : DirectLaunch D p q T v) (G : DirectLaunch D p q S w)
    (hr : dilation p q w = dilation p q v)
    (he : launchEnergy D p q w = launchEnergy D p q v) : T = S ∧ w = v := by
  obtain ⟨P,H,hx,hy,rfl⟩ := H
  obtain ⟨Q,G,h1,h2,rfl⟩ := G
  obtain ⟨ha,hb⟩ := launch_values (D := D) hx hy
  obtain ⟨hc,hd⟩ := launch_values (D := D) h1 h2
  rw [hd,hb] at hr
  rw [hc,ha] at he
  obtain ⟨ht,hv,hw⟩ := H.pair_unique G (h1.trans hx.symm) (h2.trans hy.symm) hr he
  exact ⟨ht,by rw [hv,hw]⟩

variable [ProperSpace E]

theorem direct_energy (D : Euler ι) (hp : independent p q) {e : ℝ} (he : 0 ≤ e) :
    ∃! z : ℝ × (E × E), DirectLaunch D p q z.1 z.2 ∧ launchEnergy D p q z.2 = e := by
  obtain ⟨R,A⟩ := schedule_exists D hp
  obtain ⟨a,ha,ha',_,h1⟩ := A.large_for_short e he
  obtain ⟨b,hb,_,_,h2⟩ := A.small_negative one_pos one_pos
  have hc : ContinuousOn (energyCurve D R) (Icc a b) :=
    A.observed.fst.mono (fun _ h => ha.trans_le h.1)
  obtain ⟨t,ht,hg⟩ := intermediate_value_Ioo' (ha'.trans hb).le hc
    (show e ∈ Ioo (energyCurve D R b) (energyCurve D R a) from ⟨h2.trans_le he,h1⟩)
  have ht' := ha.trans ht.1
  have F := A.valid t ht'
  have hx := A.x t ht'
  have hy := A.y t ht'
  change (R t).h D t = e at hg
  refine ⟨(t,-(R t).v t,-(R t).w t),
    ⟨⟨_,F,hx,hy,rfl⟩,(launch_values (D := D) hx hy).1.trans hg⟩,?_⟩
  rintro ⟨s,w⟩ ⟨⟨P,G,hs,hs',hval⟩,hw⟩
  dsimp only at G hs hs' hval hw
  subst w
  have h : P.h D s = e := (launch_values (D := D) hs hs').1.symm.trans hw
  obtain ⟨hd,hv,hw'⟩ := F.energy_unique G (hs.trans hx.symm) (hs'.trans hy.symm)
    (he.trans_eq hg.symm) (h.trans hg.symm)
  exact Prod.ext hd.symm (by simp only [hv,hw'])

theorem direct_dilation (D : Euler ι) (hp : independent p q) {d : ℝ} (hd : 0 ≤ d) :
    ∃! z : ℝ × (E × E), DirectLaunch D p q z.1 z.2 ∧ dilation p q z.2 = d := by
  obtain ⟨R,A⟩ := schedule_exists D hp
  obtain ⟨a,ha,ha',h1,_⟩ := A.large_for_short d hd
  obtain ⟨b,hb,h2,_⟩ := A.small_negative one_pos one_pos
  have hc : ContinuousOn (radialCurve R) (Icc a b) :=
    A.observed.snd.mono (fun _ h => ha.trans_le h.1)
  obtain ⟨t,ht,hg⟩ := intermediate_value_Ioo' (ha'.trans hb).le hc
    (show d ∈ Ioo (radialCurve R b) (radialCurve R a) from ⟨h2.trans_le hd,h1⟩)
  have ht' := ha.trans ht.1
  have F := A.valid t ht'
  have hx := A.x t ht'
  have hy := A.y t ht'
  change (R t).radial t = d at hg
  refine ⟨(t,-(R t).v t,-(R t).w t),
    ⟨⟨_,F,hx,hy,rfl⟩,(launch_values (D := D) hx hy).2.trans hg⟩,?_⟩
  rintro ⟨s,w⟩ ⟨⟨P,G,hs,hs',hval⟩,hw⟩
  dsimp only at G hs hs' hval hw
  subst w
  have h : P.radial s = d := (launch_values (D := D) hs hs').2.symm.trans hw
  obtain ⟨he,hv,hw'⟩ := F.dilation_unique G (hs.trans hx.symm) (hs'.trans hy.symm)
    (hd.trans_eq hg.symm) (h.trans hg.symm)
  exact Prod.ext he.symm (by simp only [hv,hw'])

/-- For every starting triangle, a nonempty interval immediately below
zero has at least two distinct direct launches at every energy there. -/
theorem negative_interval (D : Euler ι) (hp : independent p q) :
    ∃ e₀ < (0:ℝ), ∀ e ∈ Ioo e₀ 0, ∃ (t s : ℝ) (v w : E × E),
      t < s ∧ v ≠ w ∧ DirectLaunch D p q t v ∧ DirectLaunch D p q s w ∧
      launchEnergy D p q v = e ∧ launchEnergy D p q w = e := by
  obtain ⟨R,A⟩ := schedule_exists D hp
  obtain ⟨a,ha,ha',_,h1⟩ := A.large_for_short 0 le_rfl
  obtain ⟨b,hb,_,_,h2⟩ := A.small_negative one_pos one_pos
  have hb' := one_pos.trans hb
  refine ⟨(R b).h D b,h2,fun e he => ?_⟩
  obtain ⟨c,hc,_,h3,_⟩ := A.small_negative (neg_pos.mpr he.2) hb'
  rw [neg_neg] at h3
  have hf : ContinuousOn (energyCurve D R) (Ioi 0) := A.observed.fst
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Ioo' (ha'.trans hb).le
    (hf.mono (fun _ h => ha.trans_le h.1)) (show e ∈ Ioo _ _ from ⟨he.1,he.2.trans h1⟩)
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Ioo hc.le
    (hf.mono (fun _ h => hb'.trans_le h.1)) (show e ∈ Ioo _ _ from ⟨he.1,h3⟩)
  let v (u : ℝ) := (-(R u).v u,-(R u).w u)
  have H (u : ℝ) (hu : 0 < u) : DirectLaunch D p q u (v u) :=
    ⟨_,A.valid u hu,A.x u hu,A.y u hu,rfl⟩
  have hv := H t (ha.trans ht.1)
  have hw := H s (hb'.trans hs.1)
  have hl := ht.2.trans hs.1
  refine ⟨t,s,v t,v s,hl,?_,hv,hw,?_,?_⟩
  · intro heq
    exact hl.ne (hv.time_injective (heq.symm ▸ hw))
  · exact (launch_values (D := D) (A.x t (ha.trans ht.1)) (A.y t (ha.trans ht.1))).1.trans ht'
  exact (launch_values (D := D) (A.x s (hb'.trans hs.1)) (A.y s (hb'.trans hs.1))).1.trans hs'

end ThreeBody
