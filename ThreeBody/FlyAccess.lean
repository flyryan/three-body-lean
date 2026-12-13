module

public import ThreeBody.FlyRoute

/-! # A strict residual momentum condition on a finite piece of the motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

def guarded (d : ℝ) (p : Phase) := Anchor d p ∧ secure p
def access (d : ℝ) (p : Phase) := reaches d (Anchor d) p
def locked (d : ℝ) (p : Phase) := reaches d (guarded d) p

lemma secure_at (ha : Anchor d p) (hs : secure p) : ∀ᶠ q in 𝓝 p, secure q := by
  have hh : 0 < height p := lt_trans (by norm_num) ha.tall
  have hw : ContinuousAt (fun q => 2000/height q) p :=
    continuousAt_const.div height_cont.continuousAt hh.ne'
  exact hw.eventually_lt momentum_cont.abs.continuousAt hs

lemma guarded_open (h : guarded d p) : ∀ᶠ q in 𝓝 p, guarded d q :=
  h.1.open_at.and (secure_at h.1 h.2)

lemma reaches.open_at {P : Phase → Prop} (H : reaches d P p)
    (ho : ∀ q, P q → ∀ᶠ b in 𝓝 q, P b) : ∀ᶠ a in 𝓝 p, reaches d P a := by
  obtain ⟨T,ht,q,G,hq⟩ := H
  filter_upwards [G.forward (ho _ hq)] with a ha
  exact ⟨T,ht,ha⟩

lemma locked.open_at (H : locked d p) : ∀ᶠ q in 𝓝 p, locked d q :=
  reaches.open_at H fun _ h => guarded_open h

lemma locked.weaker (H : locked d p) : access d p := by
  obtain ⟨T,hT,q,G,ha,_⟩ := H
  exact ⟨T,hT,q,G,ha⟩

lemma access.crosses (H : access d p) : Lift.crosses d 1 p := by
  obtain ⟨T,hT,q,G,ha⟩ := H
  obtain ⟨z,hz,rfl,H,hn⟩ := G.path
  exact ⟨T,hT,z,hz,H,hn,by linarith only [ha.tall],ha.up,ha.short⟩

lemma Future.routes (Z : Future z) (hd : 0 < d) (ha : Anchor d (z 0))
    (hf : Constraints (z 0)) (ht : 0 ≤ t) :
    Route d t (z 0) (z t) ∧ Anchor d (z t) := by
  have hh {s} (h : s ∈ Icc 0 t) := (Z.part t).anchor hd ha hf.defect_one h
  exact ⟨(Z.part t).route ht (fun _ h => (hh h).close hd),hh (right_mem_Icc.mpr ht)⟩

lemma Route.finish (G : Route d T p (z 0)) (hT : 0 < T)
    (Z : Future z) (hd : 0 < d) (ha : Anchor d (z 0))
    (hf : Constraints (z 0)) (ht : 0 ≤ t) (hj : secure (z t)) : locked d p := by
  obtain ⟨hr,hh⟩ := Z.routes hd ha hf ht
  exact ⟨T+t,add_pos_of_pos_of_nonneg hT ht,_,G.trans hr,hh,hj⟩

lemma Route.advance (G : Route d T p (z 0)) (hT : 0 < T)
    (Z : Future z) (hd : 0 < d) (ha : Anchor d (z 0))
    (hf : Constraints (z 0)) (hn : ¬ locked d p) :
    ∀ t ≥ 0, ¬ secure (z t) :=
  fun _ ht h => hn (G.finish hT Z hd ha hf ht h)

end ThreeBody.Release.Escape.Lift
