module

public import ThreeBody.SpaceReadProgram

/-! # The three ordinary problems at signed offsets from a known contact -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

structure Example where
  sys : Enclosures.System
  seed : Seed
  index : Fin 3

structure Model (a : Example) (e : ℝ) (z : ℝ → Phase) : Prop where
  run : Run a.sys.physical e z
  forever : lifetime a.sys.physical e z = univ
  spec : a.seed.Spec a.sys.physical e (pack (z 0) 0)
  check : a.seed.test a.index = true

def Genuine (a : Example) := ∃ e z, Model a e z

variable {a : Example} {ε : ℚ}

theorem Model.isolated (h : Model a e z) :
    Isolated a.sys.physical e a.index (globe a.sys.physical e z 0) := by
  rw [h.run.globe_zero]
  exact Seed.isolated h.spec h.check

lemma Model.ordinary (h : Model a e z) (ht : |t| ≤ 12 * width a.sys.physical e) :
    Sundman.ordinary (orbit a.sys.physical e z (stamp (globe a.sys.physical e z t))) ↔ t ≠ 0 :=
  h.isolated.only h.run ht

lemma Genuine.usable (h : Genuine a) : Usable a.seed.input := by
  obtain ⟨e,z,hz⟩ := h
  exact Reading.usable (Seed.describes hz.spec) hz.run.series

def systems (g : ℚ) (h : 0 < g) : Enclosures.System where
  a := known 1
  b := known 2
  c := known 5
  g := known g
  ha := by norm_num
  hb := by norm_num
  hc := by norm_num
  hg := by rw [Number.val_known]; exact_mod_cast h

def pair₁ : Example := ⟨systems (363/512) (by norm_num),binary₁,0⟩
def pair₂ : Example := ⟨systems (847/12800) (by norm_num),binary₂,1⟩
def pair₃ : Example := ⟨systems (363/1600) (by norm_num),binary₃,2⟩

lemma physical₁ : pair₁.sys.physical = Examples.masses₁ := by
  norm_num [pair₁,systems,Enclosures.System.physical,Examples.masses₁]

theorem model₁ : ∃ z, Model pair₁ (-2) z ∧ z 0 = Examples.first := by
  obtain ⟨z,hz,_⟩ := Examples.pair₁
  refine ⟨z,⟨?_,?_,?_,binary₁_test⟩,hz.initial⟩
  · rw [physical₁]; exact hz.run
  · rw [physical₁]; exact hz.forever
  rw [physical₁,hz.initial]
  exact binary₁_spec

theorem genuine₁ : Genuine pair₁ := by
  obtain ⟨z,hz,_⟩ := model₁
  exact ⟨_,_,hz⟩

lemma physical₂ : pair₂.sys.physical = Examples.masses₂ := by
  norm_num [pair₂,systems,Enclosures.System.physical,Examples.masses₂]

theorem model₂ : ∃ z, Model pair₂ 0 z ∧ z 0 = Examples.second := by
  obtain ⟨z,hz,_⟩ := Examples.pair₂
  refine ⟨z,⟨?_,?_,?_,binary₂_test⟩,hz.initial⟩
  · rw [physical₂]; exact hz.run
  · rw [physical₂]; exact hz.forever
  rw [physical₂,hz.initial]
  exact binary₂_spec

theorem genuine₂ : Genuine pair₂ := by
  obtain ⟨z,hz,_⟩ := model₂
  exact ⟨_,_,hz⟩

lemma physical₃ : pair₃.sys.physical = Examples.masses₃ := by
  norm_num [pair₃,systems,Enclosures.System.physical,Examples.masses₃]

theorem model₃ : ∃ z, Model pair₃ 3 z ∧ z 0 = Examples.third := by
  obtain ⟨z,hz,_⟩ := Examples.pair₃
  refine ⟨z,⟨?_,?_,?_,binary₃_test⟩,hz.initial⟩
  · rw [physical₃]; exact hz.run
  · rw [physical₃]; exact hz.forever
  rw [physical₃,hz.initial]
  exact binary₃_spec

theorem genuine₃ : Genuine pair₃ := by
  obtain ⟨z,hz,_⟩ := model₃
  exact ⟨_,_,hz⟩

end Reading

end ThreeBody.Space
