module

public import ThreeBody.Continuation
public import ThreeBody.Arc

/-! # Every nonconstant full-rank equal-mass ejection reaches its first alignment -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P Q R : Path E} {T S L : ℝ}

structure Extension (P : Path E) (T S : ℝ) (Q : Path E) : Prop where
  time : T ≤ S
  arc : Motion equal S Q
  free : Unaligned Q S
  agree : EqOn Q.state P.state (Ioo 0 T)

def clocks (P : Path E) (T : ℝ) : Set ℝ := {S | ∃ Q, Extension P T S Q}

namespace Extension
variable (H : Extension P T S Q)
include H

lemma compatible (ht : 0 < T) (G : Extension P T L R)
    {u : ℝ} (hu : 0 < u) (huS : u < S) (huL : u < L) : Q.state u = R.state u := by
  have h := le_min H.time G.time
  have h' := ht.trans_le h
  obtain ⟨s,hs,hst⟩ := exists_between ht
  have he : Q.state s = R.state s := (H.agree ⟨hs,hst⟩).trans (G.agree ⟨hs,hst⟩).symm
  exact (H.arc.restrict h' (min_le_left _ _)).state_unique
    (G.arc.restrict h' (min_le_right _ _)) ⟨hs,hst.trans_le h⟩ he ⟨hu,lt_min huS huL⟩

lemma bound {s : ℝ} (hs : s ∈ Ioo 0 T) (hz : P.zeta s < 1) :
    S ≤ horizon s (P.I s) (P.radial s) (P.zeta s) := by
  have he := H.agree hs
  simp only [Path.state,Prod.mk.injEq] at he
  have hi : Q.I s = P.I s := by rw [Path.I,he.1.1,he.1.2]; rfl
  have hd : Q.radial s = P.radial s := by rw [Path.radial,he.1.1,he.1.2,he.2.1,he.2.2]; rfl
  have he' : Q.zeta s = P.zeta s := by
    rw [Path.zeta,hi,Path.detGram,he.1.1,he.1.2]; rfl
  rw [← hi,← hd,← he']
  exact (H.arc.duration_bound H.free ⟨hs.1,hs.2.trans_le H.time⟩ (he'.trans_lt hz)).le

end Extension

namespace Motion
variable (H : Motion equal T P) (U : Unaligned P T)
include H U

lemma initial_clock : T ∈ clocks P T :=
  ⟨P,le_rfl,H,U,fun _ _ => rfl⟩

lemma sup_prefix (hb : BddAbove (clocks P T)) :
    ∃ Q, Prefix (sSup (clocks P T)) Q ∧ EqOn Q.state P.state (Ioo 0 T) := by
  let L := sSup (clocks P T)
  have ht : T ≤ L := le_csSup hb (H.initial_clock U)
  have hL : 0 < L := H.time.trans_le ht
  have hchoice (t : ℝ) (_h : t ∈ Ioo 0 L) : ∃ S Q, t < S ∧ Extension P T S Q := by
    obtain ⟨S,⟨Q,hQ⟩,hS⟩ := exists_lt_of_lt_csSup
      (show (clocks P T).Nonempty from ⟨T,H.initial_clock U⟩) _h.2
    exact ⟨S,Q,hS,hQ⟩
  choose d f hd hf using hchoice
  let Q := Path.ofState (fun t => if h : t ∈ Ioo 0 L then (f t h).state t else P.state t)
  have heq (t : ℝ) (h : t ∈ Ioo 0 L) : Q.state t = (f t h).state t := by
    change (if h : t ∈ Ioo 0 L then (f t h).state t else P.state t) = _
    exact dite_eq_left h
  have h0 : Q.state 0 = P.state 0 := by
    change (if h : (0:ℝ) ∈ Ioo 0 L then (f 0 h).state 0 else P.state 0) = _
    exact dite_eq_right (fun h => (lt_irrefl (0:ℝ)) h.1)
  refine ⟨Q,⟨hL,?_⟩,?_⟩
  · intro b h
    let R := f b h
    have G : Extension P T (d b h) R := hf b h
    have hv : EqOn Q.state R.state (Ioc 0 b) := by
      intro u hu
      have huL : u ∈ Ioo 0 L := ⟨hu.1,hu.2.trans_lt h.2⟩
      exact (heq u huL).trans ((hf u huL).compatible H.time G hu.1
        (hd u huL) (hu.2.trans_lt (hd b h)))
    have he : EqOn (fun t => (Q.state t).1) (fun t => (R.state t).1) (Icc 0 b) := by
      intro u hu
      rcases hu.1.eq_or_lt with h'|h'
      · subst u
        change (Q.state 0).1 = (R.state 0).1
        rw [h0]
        simp only [Path.state,H.x0,H.y0,G.arc.x0,G.arc.y0]
      exact congrArg Prod.fst (hv ⟨h',hu.2⟩)
    refine ⟨(G.arc.restrict h.1 (hd b h).le).congr
      (fun _ h' => congrArg Prod.fst (he h'))
      (fun _ h' => congrArg Prod.snd (he h'))
      (fun _ h' => congrArg (fun p => p.2.1) (hv (Ioo_subset_Ioc_self h')))
      (fun _ h' => congrArg (fun p => p.2.2) (hv (Ioo_subset_Ioc_self h'))),?_⟩
    intro u hu
    change 0 < gram (Q.state u)
    rw [hv (Ioo_subset_Ioc_self hu)]
    exact G.free u ⟨hu.1,hu.2.trans (hd b h)⟩
  intro u hu
  have h : u ∈ Ioo 0 L := ⟨hu.1,hu.2.trans_le ht⟩
  exact (heq u h).trans ((hf u h).agree hu)

theorem first_hit [CompleteSpace E] {s : ℝ} (hs : s ∈ Ioo 0 T) (hz : P.zeta s < 1) :
    ∃ S Q, T ≤ S ∧ S < horizon s (P.I s) (P.radial s) (P.zeta s) ∧
      FirstHit equal S Q ∧ EqOn Q.state P.state (Ioo 0 T) ∧ Q.x T = P.x T ∧ Q.y T = P.y T := by
  have hb : BddAbove (clocks P T) := by
    refine ⟨horizon s (P.I s) (P.radial s) (P.zeta s),?_⟩
    rintro S ⟨Q,hQ⟩
    exact hQ.bound hs hz
  let L := sSup (clocks P T)
  have hT : T ≤ L := le_csSup hb (H.initial_clock U)
  obtain ⟨R,G,hR⟩ := H.sup_prefix U hb
  obtain ⟨Q,hQ,hU,hQR⟩ := G.close
  have hx : EqOn Q.state P.state (Ioo 0 T) :=
    fun _ h => (hQR ⟨h.1,h.2.trans_le hT⟩).trans (hR h)
  have hn : 0 ≤ Q.detGram L := by
    apply ge_of_tendsto (end_tendsto hQ.time hQ.det_cont)
    filter_upwards [Ioo_mem_nhdsLT hQ.time] with u hu
    exact (hU u hu).le
  have hline : Q.detGram L = 0 := by
    by_contra hne
    obtain ⟨S,hS,F,hF,hW,hFQ⟩ := hQ.prolong hU (lt_of_le_of_ne hn (Ne.symm hne))
    have hm : S ∈ clocks P T := ⟨F,hT.trans hS.le,hF,hW,
      fun _ h => (hFQ ⟨h.1,h.2.trans_le hT⟩).trans (hx h)⟩
    exact hS.not_ge (le_csSup hb hm)
  have he := hx hs
  simp only [Path.state,Prod.mk.injEq] at he
  have hi : Q.I s = P.I s := by rw [Path.I,he.1.1,he.1.2]; rfl
  have hd : Q.radial s = P.radial s := by rw [Path.radial,he.1.1,he.1.2,he.2.1,he.2.2]; rfl
  have hz' : Q.zeta s = P.zeta s := by
    rw [Path.zeta,hi,Path.detGram,he.1.1,he.1.2]; rfl
  have ha := hQ.restrict H.time hT
  refine ⟨L,Q,hT,?_,⟨hQ,hU,hline⟩,hx,?_,?_⟩
  · rw [← hi,← hd,← hz']
    exact hQ.duration_bound hU ⟨hs.1,hs.2.trans_le hT⟩ (hz'.trans_lt hz)
  · exact end_eq H.time ha.xc H.xc (fun _ h => congrArg (fun p => p.1.1) (hx h))
  · exact end_eq H.time ha.yc H.yc (fun _ h => congrArg (fun p => p.1.2) (hx h))

end Motion

end ThreeBody
