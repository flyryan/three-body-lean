module

public import Horizon.History
public import Chords.Answer

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}

def leanOn (q : Row ι ℝ) : Prop :=
  ∃ n : V ℝ, n ≠ 0 ∧ ∀ i j, (q i-q j) ⬝ᵥ n=0

def angle (u : Row ι ℝ) (x : V ℝ) : ι → ℝ := fun i => u i ⬝ᵥ x

def cut {R : Type} [Sub R] (σ : Label → ι) (a : ι → R) : V R :=
  fun i => a (σ i.succ) - a (σ 0)

omit [Fintype ι] in
lemma slice (σ : Label → ι) (u : Row ι ℝ) (x : V ℝ) :
    row (u ∘ σ) x=cut σ (angle u x) := by
  funext i
  exact row_entry' _ _ _

omit [Fintype ι] in
lemma leanOn.slice (g : leanOn u) (σ : Label → ι) : Flat (u ∘ σ) := by
  obtain ⟨n,a,b⟩ := g
  exact ⟨n,a,fun i j => b _ _⟩

lemma leanOn.shift (g : leanOn u) (c : ℝ) (m : ι → ℝ) :
    leanOn (u+c • force m u) := by
  obtain ⟨n,a,b⟩ := g
  refine ⟨n,a,fun i j=>?_⟩
  have w (k : ι) : u k ⬝ᵥ n=u i ⬝ᵥ n := sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans (b k i))
  simp only [Pi.add_apply, Pi.smul_apply, sub_dotProduct, add_dotProduct,
    smul_dotProduct, along_force w m, smul_zero, add_zero,w j,sub_self]

omit [Fintype ι] in
lemma pick_d {t : ℝ} {u : Row ι ℝ} (d : HasDerivAt q u t) (σ : Label → ι) :
    HasDerivAt (fun r => q r ∘ σ) (u ∘ σ) t :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp d (σ i)

lemma cancel (g : leanOn u) (σ : Label → ι) (m : ι → ℝ) (x y z : V ℝ) :
    tri (row (force m u ∘ σ) x) (row (u ∘ σ) y) (row (u ∘ σ) z) +
    tri (row (u ∘ σ) x) (row (force m u ∘ σ) y) (row (u ∘ σ) z) +
    tri (row (u ∘ σ) x) (row (u ∘ σ) y) (row (force m u ∘ σ) z)=0 := by
  have e : HasDerivAt (fun s : ℝ => u+s • force m u) (force m u) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (force m u)).const_add u
  have d := pick_d e σ
  have h := zero_d (tri_d (row_d d x) (row_d d y) (row_d d z))
    (Eventually.of_forall (fun s => ((g.shift s m).slice σ).vanish x y z))
  simpa only [zero_smul,add_zero] using h

lemma drop {t : ℝ} (s : Physical m I q v) (e : t∈I)
    (h : ∀ᶠ r in 𝓝 t,leanOn (q r)) (σ : Label → ι) (x y z : V ℝ) :
    drift (q t ∘ σ) (v t ∘ σ) x y z=0 := by
  have d := row_d (pick_d (s.first t e) σ)
  have a := row_d (pick_d (s.second t e) σ)
  have k := zero_dd (tri_d_two (f:=fun u => row (q u ∘ σ) x) (g:=fun u => row (q u ∘ σ) y)
    (h:=fun u => row (q u ∘ σ) z) (F:=fun u => row (v u ∘ σ) x) (G:=fun u => row (v u ∘ σ) y)
    (H:=fun u => row (v u ∘ σ) z) (d x) (d y) (d z) (a x) (a y) (a z))
    (h.mono (fun _ w => (w.slice σ).vanish x y z))
    ((s.open_time.eventually_mem e).mono fun u w =>
      let k := row_d (pick_d (s.first u w) σ)
      tri_d (k x) (k y) (k z))
  rw [Horizon.dd, cancel h.self_of_nhds, zero_add] at k
  exact (mul_eq_zero.mp k).resolve_left two_ne_zero

end Beam
