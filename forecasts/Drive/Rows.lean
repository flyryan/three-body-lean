module

public import Drive.Table
public import Drive.Sharp

@[expose] public section
noncomputable section
namespace Drive
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Seven (masses)
open Ephem
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3} {D : Set ℝ}
  {a b c d e k s t T u v l h r p q x y σ ε θ θ₀ : ℝ} {i j : ℕ}

variable {R:ℝ→ℝ} {τ:ℕ→ℝ}

def Maximum (R:ℝ→ℝ) := {t∈Icc (72:ℝ) 1000|IsLocalMax R t}
def Minimum (R:ℝ→ℝ) := {t∈Icc (72:ℝ) 1000|IsLocalMin R t}
def Critical (R:ℝ→ℝ) := {t∈Icc (72:ℝ) 1000|deriv R t=0}

lemma Table.ordered (g:Table R τ):StrictMonoOn τ (Iio 2158):=by
  intro i hi j hj h
  exact (g.turn i hi).inside.2.trans_le ((increasing.monotone h).trans (g.turn j hj).inside.1.le)

lemma Table.moment (g:Table R τ) (ht:t∈Critical R):∃ i<2158,τ i=t:=by
  obtain ⟨i,hi,z⟩:=covered ht.1
  exact ⟨i,hi,((g.turn i hi).only z ht.2).symm⟩

lemma Table.at_peak (g:Table R τ) (hi:i<1079):
    τ (2*i)∈ Maximum R ∧ ¬ IsLocalMin R (τ (2*i)):=by
  have v:=g.turn (2*i) (by omega)
  rw [sign_even] at v
  exact ⟨⟨Ioo_subset_Icc_self (g.time _ (by omega)),v.upper.1⟩,v.upper.2⟩

lemma Table.at_base (g:Table R τ) (hi:i<1079):
    τ (2*i+1)∈ Minimum R ∧ ¬ IsLocalMax R (τ (2*i+1)):=by
  have v:=g.turn (2*i+1) (by omega)
  rw [sign_odd] at v
  exact ⟨⟨Ioo_subset_Icc_self (g.time _ (by omega)),v.lower.1⟩,v.lower.2⟩

lemma Table.criticals (g:Table R τ):
    Critical R=range (fun i:Fin 2158=>τ i):=by
  ext t;constructor
  · intro h
    obtain ⟨i,hi,e⟩:=g.moment h
    exact ⟨⟨i,hi⟩,e⟩
  rintro ⟨i,rfl⟩
  exact ⟨Ioo_subset_Icc_self (g.time i i.isLt),(g.turn i i.isLt).zero⟩

lemma Table.maxima (g:Table R τ):
    Maximum R=range (fun i:Fin 1079=>τ (2*i.val)):=by
  ext t;constructor
  · intro h
    obtain ⟨i,hi,rfl⟩:=g.moment ⟨h.1,h.2.deriv_eq_zero⟩
    rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
    · exact ⟨⟨j,by omega⟩,by change τ (2*j)=_;congr 1;omega⟩
    subst i
    exact ((g.at_base (i:=j) (by omega)).2 h.2).elim
  rintro ⟨i,rfl⟩
  exact (g.at_peak i.isLt).1

lemma Table.minima (g:Table R τ):
    Minimum R=range (fun i:Fin 1079=>τ (2*i.val+1)):=by
  ext t;constructor
  · intro h
    obtain ⟨i,hi,rfl⟩:=g.moment ⟨h.1,h.2.deriv_eq_zero⟩
    rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
    · rw [←two_mul] at e;subst i
      exact ((g.at_peak (i:=j) (by omega)).2 h.2).elim
    exact ⟨⟨j,by omega⟩,by change τ (2*j+1)=_;rw [e]⟩
  rintro ⟨i,rfl⟩
  exact (g.at_base i.isLt).1

end Drive
