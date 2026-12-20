module

public import MassPath.Pencil
public import MassPath.Direction

@[expose] public section
noncomputable section
namespace MassPath
open LineOpen Four LineGuard Set Filter Topology
open scoped Matrix Classical

variable {m : Vec ℝ} {v : Fin 4→ℕ} {P : Equation} {t : ℝ}

def positive := {m : Vec ℝ | ∀ i, 0<m i}

def zone (P : Equation) := positive ∩ region P

lemma open_zone (P : Equation) : IsOpen (zone P) :=
  pos_open.inter (region_open P)

lemma up (a : m∈positive) (u : 0≤t) (v : Fin 4→ℕ) :
    change m (slope v) t ∈ positive :=
  fun i=>add_pos_of_pos_of_nonneg (a i) (mul_nonneg u (Nat.cast_nonneg _))

lemma regular (a : m∈positive) (b : slope v∈region P) (u : 0≤t)
    (n : t∉exceptions P m (slope v)) : change m (slope v) t∈zone P := by
  have x:=up a u v
  exact ⟨x,test (a 0).ne' b (x 0).ne' n⟩

theorem available (D : ℕ) (F : Finset ℝ) (e : F.card≤D) {h : ℝ} (z : 0<h) :
    ∃ k : ℕ,k≤D ∧ k*h∉F := by
  by_contra! p
  let f:= fun i : ℕ=>(i:ℝ)*h
  have b : Function.Injective f:=fun _ _ t=>Nat.cast_injective (mul_right_cancel₀ z.ne' t)
  have s : (Finset.range (D+1)).image f ⊆ F := by
    intro i t
    obtain ⟨j,g,rfl⟩:=Finset.mem_image.mp t
    exact p j (Nat.le_of_lt_succ (Finset.mem_range.mp g))
  have c:=(Finset.card_le_card s).trans e
  rw [Finset.card_image_of_injective _ b,Finset.card_range] at c
  exact (Nat.not_succ_le_self D) c

lemma punctured (F : Finset ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), t∉F := by
  have h : ∀ᶠ t in 𝓝 (0:ℝ), t∈((F.erase 0 : Finset ℝ) : Set ℝ)ᶜ :=
    ((F.erase 0).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (show (0:ℝ) ∈ ((F.erase 0 : Finset ℝ) : Set ℝ)ᶜ from by simp))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht et
  exact fun z=>ht (Finset.mem_erase.mpr ⟨(show 0<t from et).ne',z⟩)

lemma at_end (F : Finset ℝ) : ∀ᶠ t in atTop, t∉F := by
  obtain ⟨d,h⟩:=F.finite_toSet.bddAbove
  filter_upwards [eventually_gt_atTop d] with t ht
  exact fun e=>ht.not_ge (h e)

end MassPath
