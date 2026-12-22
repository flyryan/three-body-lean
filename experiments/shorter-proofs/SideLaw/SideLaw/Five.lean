module

public import SideLaw.Propagation
public import SideLaw.Frame
public import SideLaw.Lifetime

/-! # Identification by the three distance jets, without a global time change -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace ThreeBody.Space.Sides.Direct
open ThreeBody.Release
open Congruence
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}

lemma rigid (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : Equivalent P V Q W) {t : ℝ} (ht : t ∈ D) :
    distances (f t) = distances (g t) := by
  obtain ⟨_,R,x,y,_,_,eq⟩ := transport H K he
  change (‖a (f t)‖,‖b (f t)‖,‖c (f t)‖) = (‖a (g t)‖,‖b (g t)‖,‖c (g t)‖)
  simp only [← eq t ht,a_shift,b_shift,c_shift,LinearIsometryEquiv.norm_map]

lemma realize (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hm : Match P V Q W) : History D F f g := by
  have same {t} (ht : t ∈ D ∩ F) : distances (f t) = distances (g t) := by
    rcases hm with ⟨hr,hd|hu⟩
    · exact rigid H K (criterion.mpr ⟨hr,hd⟩) ht.1
    obtain ⟨_,ha,hb⟩ := equilateral H K hu hr ht
    exact ha.trans hb.symm
  have hd := Signal.same_interval H K (fun _ ht => size_from_lengths M (same ht))
  exact ⟨hd,fun _ ht => same ⟨ht,hd ▸ ht⟩⟩

lemma launch (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Observations 5 f g ↔ Match P V Q W := by
  have hf := dynamics H ho
  have hg := dynamics K hp
  rw [←show Three 5 (observed f) (observed g) ↔ Observations 5 f g from
    ⟨observe hf,convert_obs hf hg⟩,compare_all hf hg,rows_iff,triple_inputs H,triple_inputs K,
    skew_inputs H,skew_inputs K,uniform_inputs H,Match]

end ThreeBody.Space.Sides.Direct

namespace ThreeBody.Space.Sides
open Direct
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
variable {F : Set ℝ} {Q W : Triple3} {n : ℕ}

theorem five (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Observations 5 f g ↔ History D F f g :=
  ⟨fun h => realize H K ((launch H K ho hp).mp h),fun h => h.tests H 5⟩

theorem inputs (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Match P V Q W ↔ History D F f g :=
  ⟨realize H K,fun h => (launch H K ho hp).mp (h.tests H 5)⟩

theorem uniform_iff (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P) :
    Uniform P V ↔ ∀ t ∈ D, Equilateral (f t) := by
  constructor
  · intro hu t ht
    obtain ⟨r,hr,_⟩ := equilateral H H hu rfl (show t ∈ D ∩ D from ⟨ht,ht⟩)
    simp only [distances,Prod.mk.injEq] at hr
    simp only [Equilateral,hr.1,hr.2.1,hr.2.2,and_self]
  intro he
  have hf := dynamics H ho
  have h₁ : (observed f).a.s =ᶠ[𝓝 (0:ℝ)] (observed f).b.s :=
    eventually_of_mem (H.flight.isOpen.mem_nhds H.flight.origin) fun _ ht => (he _ ht).1
  have h₂ : (observed f).b.s =ᶠ[𝓝 (0:ℝ)] (observed f).c.s :=
    eventually_of_mem (H.flight.isOpen.mem_nhds H.flight.origin) fun _ ht => (he _ ht).2
  have h := (hf.regular 2).1.sizes
  exact (uniform_inputs H).mp ((second_inside hf).mp ⟨h.a.congr .rfl h₁,h.b.congr .rfl h₂⟩)

variable (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
  (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q)
include H K ho hp

theorem earlier (hne : ¬ EqualLengths n (observed f)) :
    Observations (n+3) f g ↔ History D F f g := by
  refine ⟨?_,fun h => h.tests H (n+3)⟩
  intro h
  have hf := dynamics H ho
  have hg := dynamics K hp
  obtain ⟨hr,hs⟩ := (compare_orders hf hg).mp (convert_obs hf hg h)
  rw [rows_iff,triple_inputs H,triple_inputs K] at hr
  rw [skew_inputs H,skew_inputs K] at hs
  exact realize H K ⟨hr,Or.inl (hs.resolve_right hne)⟩

theorem three (hne : ¬Equilateral P) : Observations 3 f g ↔ History D F f g := by
  apply earlier (n := 0) H K ho hp
  intro h
  apply hne
  rw [← H.position]
  exact ⟨h.ab.value,h.bc.value⟩

theorem four (hne : ¬EqualRates f) : Observations 4 f g ↔ History D F f g := by
  apply earlier (n := 1) H K ho hp
  intro h
  apply hne
  have ha := h.ab.jets 1 le_rfl
  have hb := h.bc.jets 1 le_rfl
  rw [iteratedDeriv_one,iteratedDeriv_one] at ha hb
  exact ⟨ha,hb⟩

end ThreeBody.Space.Sides
