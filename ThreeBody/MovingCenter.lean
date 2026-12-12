module

public import ThreeBody.RestoreEjection

/-! # Restoring uniform motion of the center along a prefix -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

variable {q v : ℝ → Bodies E} {T t : ℝ}

lemma Masses.center_deriv (M : Masses) {V : Bodies E} (h : HasDerivAt q V t) :
    HasDerivAt (fun s => M.center (q s)) (M.center V) t := by
  have h₁ : HasDerivAt (fun s => (q s).1) V.1 t := h.fst
  have h₂ : HasDerivAt (fun s => (q s).2.1) V.2.1 t := h.snd.fst
  have h₃ : HasDerivAt (fun s => (q s).2.2) V.2.2 t := h.snd.snd
  exact (((h₁.const_smul M.m₁).add (h₂.const_smul M.m₂)).add
    (h₃.const_smul M.m₃)).const_smul M.total⁻¹

theorem fixed_vector {f : ℝ → E} (h : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t)
    {s : ℝ} (hs : s ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T) : f s = f t := by
  apply ext_inner_right ℝ
  intro u
  have hd (a : ℝ) (ha : a ∈ Ioo 0 T) : HasDerivAt (fun b => ⟪f b,u⟫) 0 a := by
    simpa only [inner_zero_left,inner_zero_right,add_zero] using
      (h _ ha).inner ℝ (hasDerivAt_const a u)
  exact const_open hd hs ht

namespace Uniform
variable {M : Masses}

theorem Eject.uniform_center (H : Eject M T q v) :
    ∃ c b : E, (∀ t ∈ Icc 0 T, M.center (q t) = c+t • b) ∧
      ∀ t ∈ Ioo 0 T, M.center (v t) = b := by
  obtain ⟨s,hs⟩ := exists_between H.time
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt (fun a => M.center (v a)) 0 t := by
    simpa only [M.center_accel] using M.center_deriv (H.newton t ht)
  let b := M.center (v s)
  have he (t : ℝ) (ht : t ∈ Ioo 0 T) : M.center (v t) = b := fixed_vector hd ht hs
  let c := M.center (q s) - s • b
  refine ⟨c,b,?_,he⟩
  have hp (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun a => M.center (q a)-a • b) 0 t := by
    have hv := M.center_deriv (H.speed _ ht)
    rw [he _ ht] at hv
    have hw := hv.sub ((hasDerivAt_id' t).smul_const b)
    rw [one_smul,sub_self] at hw
    exact hw
  have hh : EqOn (fun t => M.center (q t)) (fun t => c+t • b) (Ioo 0 T) :=
    fun _ ht => sub_eq_iff_eq_add.mp (fixed_vector hp ht hs)
  have hc : Continuous (M.center (E := E)) := by unfold Masses.center; fun_prop
  have hb : Continuous (fun t : ℝ => c+t • b) := by fun_prop
  have hj : Icc 0 T ⊆ closure (Ioo 0 T) := by rw [closure_Ioo H.time.ne]
  exact fun _ ht => hh.of_subset_closure (hc.comp_continuousOn H.positions)
    hb.continuousOn Ioo_subset_Icc_self hj ht

end Uniform

end ThreeBody
