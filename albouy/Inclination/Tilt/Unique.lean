module

public import Tilt.Physical
public import Mathlib.Analysis.ODE.ExistUnique

/-! Uniqueness on the whole open interval by local Lipschitz uniqueness. -/
@[expose] public section
noncomputable section
namespace Tilt

open Filter Set Topology

def System.motion (M : System) (z : Q ℝ × Q ℝ) := (z.2,M.accel z.1)

variable {M : System} {I : Set ℝ} {q v r w : ℝ → Q ℝ} {u : ℝ}

theorem System.law (M : System) {x : Q ℝ × Q ℝ} (h : Apart x.1) :
    ContDiffAt ℝ 1 M.motion x :=
  contDiffAt_snd.prodMk ((M.smooth h).comp (f:=Prod.fst) x contDiffAt_fst)

theorem autonomous_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {a b : ℝ → E} (o : IsOpen I) (c : IsPreconnected I)
    (ha : ∀ t ∈ I, HasDerivAt a (F (a t)) t)
    (hb : ∀ t ∈ I, HasDerivAt b (F (b t)) t)
    (reg : ∀ t ∈ I, ContDiffAt ℝ 1 F (a t))
    (hu : u ∈ I) (e : a u = b u) : EqOn a b I := by
  have prop (x) (hx : x ∈ I) : ∀ᶠ y in 𝓝[I] x, (a x=b x ↔ a y=b y) := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    by_cases same : a x = b x
    · obtain ⟨K,S,hs,lip⟩ := (reg x hx).exists_lipschitzOnWith
      have ai := (ha x hx).continuousAt.eventually (show ∀ᶠ z in 𝓝 (a x), z ∈ S from hs)
      have bi := (hb x hx).continuousAt.eventually
        (show ∀ᶠ z in 𝓝 (b x), z ∈ S from same ▸ hs)
      have times : ∀ᶠ y in 𝓝 x, y ∈ I := o.mem_nhds hx
      have eq := ODE_solution_unique_of_eventually (v:=fun _ => F) (s:=fun _ => S)
        (Eventually.of_forall fun _ => lip) ((times.mono ha).and ai) ((times.mono hb).and bi) same
      exact eq.mono fun _ h => iff_of_true same h
    · have ne := ((ha x hx).continuousAt.ne_iff_eventually_ne (hb x hx).continuousAt).mp same
      exact ne.mono fun _ h => iff_of_false same h
  intro t ht
  exact (c.induction₂ (fun x y => (a x=b x ↔ a y=b y)) prop
    (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm) hu ht).mp e

theorem Physical.unique (a : Physical M I q v) (b : Physical M I r w)
    (hu : u ∈ I) (e : q u = r u) (s : v u = w u) :
    ∀ t ∈ I, q t = r t ∧ v t = w t := by
  have eq := autonomous_unique (F:=M.motion) (a:=fun t => (q t,v t)) (b:=fun t => (r t,w t))
    a.open_time a.interval (fun t h => (a.first t h).prodMk (a.second t h))
    (fun t h => (b.first t h).prodMk (b.second t h))
    (fun t h => M.law (a.apart t h)) hu (Prod.ext e s)
  exact fun t h => ⟨congrArg Prod.fst (eq h),congrArg Prod.snd (eq h)⟩

end Tilt
