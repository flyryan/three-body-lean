module

public import LineOpen.Alternatives
public import LineOpen.Weighted

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}
open LineSeries IsLocalRing
variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]
variable {μ : Vec ℝ} {j₂ j₃ l a b t p g : ℝ} {b' t' p' : F}
local notation "X₀" => (sites j₂ j₃)
local notation "T₀" => (EqualStep.shape 1 t)
lemma at_scale {r : ℝ} (kr : Known W r) (c : Lift W μ j₂ j₃ l a b 1 t p g) (bal : Balanced μ j₂ j₃ l)
    (s : GridAt A μ X₀ l) (hb : Red A b b') (ht : Red A t t') (hr : Red A r p')
    (h : b=0 ∨ (b=1/2 ∧ r=0 ∧ bend X₀ T₀ (gravity μ X₀)=0))
    (i : b=0 → p=r) : Possible (FieldAt A) b' t' p' (b=0) := by
  obtain ⟨d,w,q⟩:=make_seed s hb ht hr
  obtain ⟨ka,-,-,kp,kg⟩:=c.known
  obtain ⟨x,e,u,z,v,i₀⟩:=norm W A a (p-r) g ka (kp.sub kr) kg
  have F₀ := frame_real s bal hb ht h w
  have j : b=0 → u=0 := fun y=>v.quiet (sub_eq_zero.mpr (i y))
  refine ⟨_,_,_,_,v.open_tuple,fun y=>by rw [j y,map_zero],?_⟩
  intro n k hn hn' index U Z W t₀ hu hz row
  rw [←q] at row
  exact F₀.test (residue A) residue_surjective (v.nscale c.scale) v.fixed j hn index
    (LineOpen.vanish w v c i₀ kr hn') t₀ hu hz row

theorem five {δ : ℝ} (c : Lift W μ j₂ j₃ l a b δ t p g) (bal : Balanced μ j₂ j₃ l)
    (s : GridAt A μ X₀ l) : Five (FieldAt A) := by
  obtain ⟨a',t₁,p₁,g₁,q,u,v⟩:=c.normal s
  have flat {i j : F} (r : Red A t₁ i) (w : Red A p₁ j) (h : b=0) :
      Possible (FieldAt A) 0 i j True := by
    have f:=at_scale u.known.2.2.2.1 u bal s (show Red A b 0 by rw [h];exact .zero) r w
      (Or.inl h) (fun _=>rfl)
    simpa only [h,eq_self] using f
  have half {i : F} (r : Red A t₁ i) (h : b=1/2)
      (k : bend X₀ (EqualStep.shape 1 t₁) (gravity μ X₀)=0) :
      Possible (FieldAt A) 34 i 0 False := by
    have z : Red A b 34 := by
      rw [h,show (34:F)=1/2 by decide +kernel]
      exact Red.one.div (Red.nat 2) (by decide)
    have f:=at_scale (Known.zero W) u bal s z r Red.zero (.inr ⟨h,rfl,k⟩) (by norm_num [h])
    norm_num [h] at f
    exact f
  rcases u.choices s v with ⟨z,k,r|r⟩|⟨z,⟨r,w⟩|⟨r,w⟩|⟨r,w⟩⟩
  · exact .inl (half r z k)
  · exact .inr (.inl (half r z k))
  · exact .inr (.inr (.inl (flat r w z)))
  · exact .inr (.inr (.inr (.inl (flat r w z))))
  · exact .inr (.inr (.inr (.inr (flat r w z))))

end LineOpen
