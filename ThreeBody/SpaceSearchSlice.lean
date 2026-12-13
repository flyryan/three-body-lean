module

public import ThreeBody.SpaceSearchPrefix

/-! # All probes at one stage read the same finite part of the input -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

/-- Equality on the exact portion of an oracle visible to one level. -/
structure Agrees (o q : Oracle) (n k : ℕ) : Prop where
  time : o.time k = q.time k
  rows : ∀ j < n, o.coeff k j = q.coeff k j

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}

variable {q : Oracle} {n k : ℕ}

lemma Agrees.sum_eq (h : Agrees o q b.N b.k) (z : ℚ) :
    value o b z = value q b z := by
  funext i
  apply Finset.sum_congr rfl
  intro m hm
  rw [h.rows m (Finset.mem_range.mp hm)]

lemma Agrees.margin_eq (h : Agrees o q b.N b.k) :
    margin o b = margin q b := by rw [margin,h.time,margin]

lemma Agrees.residual_eq (h : Agrees o q b.N b.k) (z : ℚ) :
    residual o b z = residual q b z := by rw [residual,h.time,h.sum_eq,residual]

lemma Agrees.probe_eq (h : Agrees o q b.N b.k) (z : ℚ) :
    probe o b z = probe q b z := by
  rw [Search.probe_eq,Search.probe_eq,h.residual_eq]

theorem Agrees.check_eq (h : Agrees o q b.N b.k) (ε : ℚ) :
    check o ε b = check q ε b := by
  rw [Bool.eq_iff_iff,check_iff,check_iff]
  simp only [high,midVector,h.sum_eq,h.residual_eq,h.margin_eq]

lemma Agrees.crosses_eq (h : Agrees o q b.N b.k) :
    crosses o b = crosses q b := by
  rw [Bool.eq_iff_iff,crosses_real,crosses_real,h.residual_eq,h.residual_eq,h.margin_eq]

lemma Agrees.nextBox_eq (h : Agrees o q b.N b.k) :
    nextBox o b = nextBox q b := by
  simp only [nextBox,direction,h.probe_eq,h.margin_eq]

lemma Agrees.scan_eq (h : Agrees o q b.N b.k) (ε : ℚ) (d : ℕ) :
    scan o ε d b = scan q ε d b := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih =>
    have hf : finish o ε b = finish q ε b := by rw [finish,h.check_eq,finish]
    rw [scan,scan,hf,h.nextBox_eq]
    split
    · rfl
    exact ih h

lemma Agrees.attempt_eq (h : Agrees o q n (bits n)) (ε : ℚ) (j : ℕ) :
    attempt o ε n j = attempt q ε n j := by
  let b := budgetBox (-(window j)) (window j) n
  have he : Agrees o q b.N b.k := h
  change (if crosses o b then scan o ε (bits n) b else b) =
    (if crosses q b then scan q ε (bits n) b else b)
  rw [he.crosses_eq,he.scan_eq]

lemma Agrees.windows_eq (h : Agrees o q n (bits n)) (ε : ℚ) (j : ℕ) :
    windows o ε n j = windows q ε n j := by
  induction j with
  | zero => exact h.attempt_eq ε 0
  | succ j ih =>
    have he : Agrees o q (windows o ε n j).N (windows o ε n j).k := by
      rw [(windows_order _ _ _ _).1,(windows_order _ _ _ _).2]
      exact h
    simp only [windows,he.check_eq,h.attempt_eq]
    rw [ih]

theorem Agrees.stage_eq {j : ℕ} (h : Agrees o q (stageOrder j) (bits (stageOrder j)))
    (ε : ℚ) : stage o ε j = stage q ε j :=
  h.windows_eq ε j

lemma Agrees.issue_eq (h : Agrees o q b.N b.k) (m : Weights) :
    issue o m b = issue q m b := by
  have he : (fun j : Fin b.N => o.coeff b.k j) = (fun j : Fin b.N => q.coeff b.k j) :=
    funext fun j => h.rows j j.isLt
  simp only [issue,packet,he,h.time]

end Search

end ThreeBody.Space
