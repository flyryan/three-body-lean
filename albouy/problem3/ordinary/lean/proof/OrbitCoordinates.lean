import LocalOrbit

/-! Motions of Cartesian triples and motions of the edge data are
equivalent. Taking differences removes only the centered translation. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial Filter Set Topology

structure TripleRate (p : ℝ → Triple) (d : Triple) (t : ℝ) : Prop where
  a : ∀ i, HasDerivAt (fun u => (p u).a i) (d.a i) t
  b : ∀ i, HasDerivAt (fun u => (p u).b i) (d.b i) t
  c : ∀ i, HasDerivAt (fun u => (p u).c i) (d.c i) t

lemma TripleRate.pair {p d t} (h : TripleRate p d t) :
    HasDerivAt (fun u => (p u).pair) d.pair t := by
  apply hasDerivAt_pi.mpr
  rintro (i|i)
  · exact (h.b i).fun_sub (h.a i)
  · exact (h.c i).fun_sub (h.b i)

namespace Data
variable (m : Data)

lemma body_rate {q : ℝ → Point} {v : Point} {t} (s : HasDerivAt q v t) :
    TripleRate (m.body ∘ q) (m.body v) t := by
  have h := hasDerivAt_pi.mp s
  have a (i) : HasDerivAt (fun u => (m.body (q u)).a i) ((m.body v).a i) t :=
    (HasDerivAt.const_mul m.mass⁻¹
      (((edge_deriv h .x i).const_mul (m.m₂+m.m₃)).add
      ((edge_deriv h .y i).const_mul m.m₃))).neg
  have b (i) : HasDerivAt (fun u => (m.body (q u)).b i) ((m.body v).b i) t :=
    (a i).add (edge_deriv h .x i)
  exact ⟨a,b,fun i => (b i).add (edge_deriv h .y i)⟩

lemma actual_force {p : Triple} (a : p.apart) (w : Point) :
    (m.drift (p.pair,w)).2=(m.acceleration p).pair := by
  funext i
  change sample p.pair w (C (m.forceCoord i))=_
  rw [sample_eq (p.admissible.mpr a),at_C,m.newton]

structure CartesianMotion (I : Set ℝ) (p v : ℝ → Triple) : Prop where
  op : IsOpen I
  interval : IsPreconnected I
  apart : ∀ t∈I, (p t).apart
  center : ∀ t∈I, m.Centered (p t)
  velocity : ∀ t∈I, m.Centered (v t)
  first : ∀ t∈I, TripleRate p (v t) t
  second : ∀ t∈I, TripleRate v (m.acceleration (p t)) t

variable {m} {I : Set ℝ} {z : ℝ → State} {p v : ℝ → Triple} {t : ℝ}
lemma CartesianMotion.project (c : m.CartesianMotion I p v) :
    m.Motion I (fun u => ((p u).pair,(v u).pair)) := by
  refine ⟨c.op,c.interval,fun t h => (p t).admissible.mpr (c.apart t h),?_⟩
  intro t h
  have g := (c.first t h).pair.prodMk (c.second t h).pair
  rw [←m.actual_force (c.apart t h) (v t).pair] at g
  exact g

namespace Motion
variable (c : m.Motion I z)
include c
lemma first (h : t∈I) : HasDerivAt (fun u => (z u).1) (z t).2 t :=
  (ContinuousLinearMap.fst ℝ Point Point).hasFDerivAt.comp_hasDerivAt t (c.dif t h)
lemma second (h : t∈I) : HasDerivAt (fun u => (z u).2) (m.drift (z t)).2 t :=
  (ContinuousLinearMap.snd ℝ Point Point).hasFDerivAt.comp_hasDerivAt t (c.dif t h)

lemma lift : m.CartesianMotion I (fun u => m.body (z u).1) (fun u => m.body (z u).2) := by
  have a (t) (h : t∈I) : (m.body (z t).1).apart := by
    rw [←Triple.admissible,m.body_pair];exact c.ok t h
  refine ⟨c.op,c.interval,a,fun _ _ => m.body_centered _,fun _ _ => m.body_centered _,
    fun _ h => m.body_rate (c.first h),?_⟩
  intro u h
  have d := m.actual_force (a u h) (z u).2
  rw [m.body_pair,Prod.mk.eta] at d
  have w := m.body_rate (c.second h)
  rw [d,m.centered_body (m.centered_force _)] at w
  exact w

lemma chain (h : t∈I) (f : Phase) : HasDerivAt (fun u => observe (z u) f)
    (observe (z t) (m.derivative f)) t := by
  have ev : ∀ᶠ u in 𝓝 t, Apart (z u).1 :=
    (eventually_mem_set.mpr (c.op.mem_nhds h)).mono c.ok
  have hv (i) : HasDerivAt (fun u => (z u).2 i) (value ev.self_of_nhds (m.forceCoord i)) t := by
    have d := hasDerivAt_pi.mp (c.second h) i
    change HasDerivAt _ (sample (z t).1 (z t).2 (C (m.forceCoord i))) t at d
    rwa [sample_eq ev.self_of_nhds,at_C] at d
  change HasDerivAt _ (sample (z t).1 (z t).2 (m.derivative f)) t
  rw [sample_eq ev.self_of_nhds]
  exact m.chain_rule (v:=fun u => (z u).2) ev (hasDerivAt_pi.mp (c.first h)) hv f
end Motion
end Data
end
end Three.RealPhase
