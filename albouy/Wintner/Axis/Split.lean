module

public import Axis.Momenta

/-! Choose one transverse displacement, with no moving-frame normalization. -/
@[expose] public section
noncomputable section
namespace Axis
open Four Tilt Finset
open scoped Matrix
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {D : Derivation ℤ F F} {m b z : Label→F} {q v : Row Label F}
    {i j k l : Label} {L u : V F}

variable {x : Label→F}


def along (L a : V F) := (L ⬝ᵥ a)/(L ⬝ᵥ L)
def cut (L a : V F) := a - along L a • L

theorem orth_cut {a : V F} (n : L≠0) : L ⬝ᵥ cut L a=0 := by
  rw [cut,dotProduct_sub,dotProduct_smul,along,smul_eq_mul,
    div_mul_cancel₀ _ (dot_pos n).ne',sub_self]

theorem parallel {a y : V F} (n : a≠0) (h : a ⨯₃ y=0) : y=along a y • a := by
  have e := dot_parallel h
  have g := (dot_pos n).ne'
  rw [along,div_eq_inv_mul,←smul_smul,←e,inv_smul_smul₀ g]

theorem split (n : L≠0) {a y : V F} (h : cut L a≠0)
    (e : L ⬝ᵥ (a ⨯₃ y)=0) :
    y=along L y • L + along (cut L a) (cut L y) • cut L a := by
  have b : L ⬝ᵥ (cut L a ⨯₃ cut L y)=0 := by
    simp only [cut,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
      dotProduct_sub,dotProduct_smul,dot_self_cross,dot_cross_self,e,smul_zero,sub_zero]
  have g : cut L a ⨯₃ cut L y=0 := by
    have k : L ⨯₃ (cut L a ⨯₃ cut L y)=0 := by
      rw [cross_cross_eq_smul_sub_smul',orth_cut n,dotProduct_comm _ L,orth_cut n,zero_smul,zero_smul,sub_zero]
    rw [parallel n k,along,b,zero_div,zero_smul]
  rw [←parallel h g,cut,add_sub_cancel]

structure Board (q : Row Label F) (L u : V F) (x b : Label→F) : Prop where
  axis : L≠0
  trans : u≠0
  orth : L ⬝ᵥ u=0
  repr : ∀ i, q i=x i • L + b i • u
  pivot : ∃ i,b i=1

theorem board (w : Wide q) (n : L≠0) (h : ∀ i j,L ⬝ᵥ (q i ⨯₃ q j)=0) :
    ∃ u x b, Board q L u x b := by
  obtain ⟨i,e⟩ : ∃ i,cut L (q i)≠0 := by
    by_contra! r
    have t (i) := sub_eq_zero.mp (r i)
    obtain ⟨i,j,k,s⟩ := w
    apply s
    rw [t j,t i,t k,←sub_smul,←sub_smul,map_smul,map_smul,LinearMap.smul_apply,
      cross_self,smul_zero,smul_zero]
  refine ⟨_,_,_,n,e,orth_cut n,fun j => split n e (h i j),i,?_⟩
  exact div_self (dot_pos e).ne'

theorem Board.free (p : Board q L u x b) : L ⨯₃ u≠0 := by
  intro z
  apply p.trans
  rw [parallel p.axis z,along,p.orth,zero_div,zero_smul]

end Axis
