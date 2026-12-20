import ScaleRayTriple
import ScaleRaySpecialize

/-! Regular changes of launch and pole-free test states. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set


/-- Scale the initial lengths by d and the speeds by v. Effective coupling
is the given Newton constant times 1/(d v²). -/
structure Path where
  d : ℝ → ℝ
  v : ℝ → ℝ
  r : Regular d
  s : Regular v
  hd : ∀ x : ℝ, 0 < x → 0 < d x
  hv : ∀ x : ℝ, 0 < x → 0 < v x
  weak : Tendsto (fun x => (d x * (v x)^2)⁻¹) atTop (𝓝 0)

theorem Regular.inv {f : ℝ → ℝ} (h : Regular f) (a : ∀ x : ℝ, 0 < x → 0 < f x) :
    Regular (fun x => (f x)⁻¹) := by
  obtain ⟨p,q,n,k⟩ := h
  refine ⟨q,p,?_,?_⟩
  · intro t b e
    exact (a t b).ne' (by rw [k t b,e,zero_div])
  · intro t b
    dsimp only
    rw [k t b,inv_div]

namespace Path

def length : Path :=
  ⟨fun x => x,fun _ => 1,.param,.const _,fun _ => id,fun _ _ => one_pos,
   by simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ))⟩

def speed : Path :=
  ⟨fun _ => 1,fun x => x,.const _,.param,fun _ _ => one_pos,fun _ => id,by
    simpa only [Function.comp_def,one_mul] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp
      (tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide))⟩

variable (R : Path) (p : Snapshot) (x : ℝ)

def launch : Snapshot := (times3 (R.d x) p.1,times3 (R.v x) p.2)

def level (m : Data) :=
  m.shell (m.energy (R.launch p x).1 (R.launch p x).2)
    (m.angular (R.launch p x).1 (R.launch p x).2)

def atScale (s : ℝ) (w : Snapshot) (y t : ℝ) : Snapshot :=
  (times3 (R.d x*y) w.1,times3 (R.v x/y)
    (radial t w.1 (times3 (R.d s*R.v s)⁻¹ w.2)))

variable {x p} {m : Data} {s y : ℝ} {w : Snapshot}

theorem valid (h : m.Valid p) (a : 0 < x) : m.Valid (R.launch p x) :=
  ⟨apart h.1 (R.hd x a),center h.2.1 _,center h.2.2 _⟩

theorem target (h : 0 < s) (w : Snapshot) :
    R.atScale s s w (R.d s)⁻¹ 0 = w := by
  have u := (R.hd s h).ne'
  have v := (R.hv s h).ne'
  unfold atScale
  rw [radial_zero,twice, mul_inv_cancel₀ u, div_inv_eq_mul,
    mul_comm (R.v s) (R.d s), mul_inv_cancel₀ (mul_ne_zero u v), unit3,unit3]

theorem target_valid (d : m.Valid w) (a : 0 < x) (b : 0 < y) (s t : ℝ) :
    m.Valid (R.atScale x s w y t) :=
  ⟨apart d.1 (mul_pos (R.hd x a) b), center d.2.1 _,
    center (center_add d.2.1 (center d.2.2 _) t) _⟩
end Path

end
end Three.ScaleRay
