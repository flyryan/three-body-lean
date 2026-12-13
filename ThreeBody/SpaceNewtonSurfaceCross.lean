module

public import ThreeBody.SpaceNewtonSurfaceSigns

/-! # Isolate the entry and exit times by physical inequalities. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

variable {m : Report} {ms : List Report} {gs : List Panel}

open Enclosures (Problem)
variable {P₀ : Problem} {h₀ : P₀.Valid} {T γ eQ eV : ℚ}

variable {a : Fin (ms.length+1) → ℝ} {τ : Fin ms.length → ℝ}

namespace Surface

variable {q : Pair} {e y₀ y₁ y₂ y₃ u₁ u₂ : ℝ}

/-- Proposed times are in the original clock, strictly bracketing
an entry and an exit respectively. -/
structure Ports where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving Inhabited, Repr

structure Points (F : ℝ → Triple3) (s e : ℝ) (p : Pair) (t : ℝ)
    (w : Ports) : Prop where
  a : s ≤ w.a
  ab : w.a < w.b
  b : (w.b:ℝ) ≤ t
  c : t ≤ w.c
  cd : w.c < w.d
  d : (w.d:ℝ) ≤ e
  first : 3/5 < distance F p w.a
  second : distance F p w.b < 3/5
  third : distance F p w.c < 3/5
  fourth : 3/5 < distance F p w.d

/-- The two actual crossings, including completeness on the whole
closed time window for all three pairs. -/
structure Transit (F : ℝ → Triple3) (s e : ℝ) (p : Pair) (t : ℝ)
    (w : Ports) (a b : ℝ) : Prop where
  entry : a ∈ Ioo (w.a:ℝ) (w.b:ℝ)
  exit : b ∈ Ioo (w.c:ℝ) (w.d:ℝ)
  before : a ∈ Ioo s t
  after : b ∈ Ioo t e
  negative : ∃ v < 0, HasDerivAt (distance F p) v a
  positive : ∃ v > 0, HasDerivAt (distance F p) v b
  incoming : StrictAntiOn (distance F p) (Icc a t)
  outgoing : StrictMonoOn (distance F p) (Icc t b)
  inside : ∀ x ∈ Icc s e, ∀ q, distance F q x < 3/5 ↔ q = p ∧ x ∈ Ioo a b
  equal : ∀ x ∈ Icc s e, ∀ q, distance F q x = 3/5 ↔ q = p ∧ (x = a ∨ x = b)

lemma open_root {f : ℝ → ℝ} (hx : x < y) (hc : ContinuousOn f (Icc x y))
    (ha : f x < z) (hb : z < f y) : ∃ v ∈ Ioo x y, f v = z := by
  obtain ⟨v,hv,fv⟩ := intermediate_value_Icc hx.le hc ⟨ha.le,hb.le⟩
  exact ⟨v,⟨lt_of_le_of_ne hv.1 (fun h => ha.ne (h.symm ▸ fv)),
    lt_of_le_of_ne hv.2 (fun h => hb.ne' (h ▸ fv))⟩,fv⟩

theorem Clean.transit {w : Ports} (hc : Clean F s e p t)
    (hw : Points F s e p t w) : ∃ a b, Transit F s e p t w a b := by
  have hab := (Rat.cast_lt (K := ℝ)).mpr hw.ab
  have hcd := (Rat.cast_lt (K := ℝ)).mpr hw.cd
  have hleft := (hc.cont p).mono (Icc_subset_Icc hw.a (hw.b.trans hc.here.2.le))
  have hright := (hc.cont p).mono (Icc_subset_Icc (hc.here.1.le.trans hw.c) hw.d)
  obtain ⟨a,ha,h⟩ := open_root hab hleft.neg (neg_lt_neg hw.first) (neg_lt_neg hw.second)
  have hf : distance F p a = 3/5 := neg_injective h
  obtain ⟨b,hb,hg⟩ := open_root hcd hright hw.third hw.fourth
  have hi₀ : a ∈ Ioo s t := ⟨hw.a.trans_lt ha.1,ha.2.trans_le hw.b⟩
  have ho : b ∈ Ioo t e := ⟨hw.c.trans_lt hb.1,hb.2.trans_le hw.d⟩
  have hs : ∀ x ∈ Icc a b, distance F p x ≤ 3/5 := by
    rintro x ⟨hx,hy⟩
    rcases lt_or_eq_of_le hx with hl|rfl
    · rcases lt_or_eq_of_le hy with hr|rfl
      · exact (hc.between hi₀ ho hf hg ⟨hl,hr⟩).le
      exact hg.le
    exact hf.le
  exact ⟨a,b,ha,hb,hi₀,ho,hc.enter hi₀ hf,hc.exit ho hg,
    fun x hx y hy hxy => hc.inward (hi₀.1.le.trans hx.1) hxy hy.2
      (hs x ⟨hx.1,hx.2.trans ho.1.le⟩),
    fun x hx y hy hxy => hc.outward hx.1 hxy (hy.2.trans ho.2.le)
      (hs y ⟨hi₀.2.le.trans hy.1,hy.2⟩),
    fun _ hx _ => hc.strict_iff hi₀ ho hf hg hx,fun _ hx _ => hc.equality_iff hi₀ ho hf hg hx⟩

end Surface

end Newton

end ThreeBody.Space
