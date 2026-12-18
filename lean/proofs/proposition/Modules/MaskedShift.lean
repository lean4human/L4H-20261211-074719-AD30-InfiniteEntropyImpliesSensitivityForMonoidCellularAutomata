import Mathlib

namespace MaskedShift

open Function Set Filter
open scoped Topology Uniformity SetRel ENNReal

abbrev Alphabet := ZMod 2 × ZMod 2
abbrev Lattice := Fin 2 → ℤ
abbrev Config := Lattice → Alphabet

def east : Lattice := ![1,0]

def automaton : Config →* Config where
  toFun x z := ((x z).1, (x z).1 * (x (z+east)).2)
  map_one' := by
    funext z
    change ((1 : ZMod 2), 1*1) = (1,1)
    simp
  map_mul' x y := by
    funext z
    change ((x z).1 * (y z).1,
      ((x z).1 * (y z).1) * ((x (z+east)).2 * (y (z+east)).2)) =
      ((x z).1 * (y z).1,
      ((x z).1 * (x (z+east)).2) * ((y z).1 * (y (z+east)).2))
    congr 1
    ring

theorem automaton_apply (x : Config) (z : Lattice) :
    automaton x z = ((x z).1, (x z).1 * (x (z+east)).2) := rfl

theorem finite_rule :
    ∃ (W : Finset Lattice) (rule : (W → Alphabet) → Alphabet),
      (automaton : Config → Config) = fun x z => rule (fun w => x (z + w.val)) := by
  classical
  let W : Finset Lattice := {0,east}
  have h0 : (0:Lattice) ∈ W := by simp [W]
  have hE : east ∈ W := by simp [W]
  refine ⟨W, fun q => ((q ⟨0,h0⟩).1, (q ⟨0,h0⟩).1 * (q ⟨east,hE⟩).2), ?_⟩
  funext x z
  simp [automaton_apply]

theorem continuous_automaton :
    letI : TopologicalSpace Alphabet := (⊥ : UniformSpace Alphabet).toTopologicalSpace
    Continuous (automaton : Config → Config) := by
  letI : UniformSpace Alphabet := ⊥
  letI : TopologicalSpace Alphabet := (⊥ : UniformSpace Alphabet).toTopologicalSpace
  letI : DiscreteTopology Alphabet := ⟨by rfl⟩
  apply continuous_pi
  intro z
  rw [show (fun x : Config => automaton x z) =
      (fun p : Alphabet × Alphabet => (p.1.1,p.1.1 * p.2.2)) ∘
        (fun x : Config => (x z, x (z+east))) by rfl]
  exact (continuous_of_discreteTopology : Continuous
    (fun p : Alphabet × Alphabet => (p.1.1,p.1.1 * p.2.2))).comp
      ((continuous_apply z).prodMk (continuous_apply (z+east)))

theorem commutes (u : Lattice) (x : Config) :
    automaton (fun z => x (z+u)) = fun z => automaton x (z+u) := by
  funext z
  simp [automaton_apply, add_right_comm]

def window {L A : Type*} (W : Finset L) : SetRel (L → A) (L → A) :=
  {p | ∀ z∈W, p.1 z = p.2 z}

/- The neighborhood-basis argument adapts the proof in
The Omega Institute, MonoidCADichotomyRefutation.lean,
Copyright 2026 The Omega Institute, Apache-2.0.
https://github.com/the-omega-institute/trureturing/blob/58bef2805848274e917945f3d058dae1d15162fe/D5/S1/Dynamics/Symbolic/MonoidCADichotomyRefutation.lean
-/
theorem window_basis (L A : Type*) [UniformSpace A] [DiscreteUniformity A] :
    (𝓤 (L → A)).HasBasis (fun _ : Finset L => True) (window (A := A)) := by
  classical
  rw [Pi.uniformity]
  simp_rw [DiscreteUniformity.eq_principal_setRelId, Filter.comap_principal]
  refine (Filter.hasBasis_iInf_principal_finite
    (fun i : L => (fun p : (L → A) × (L → A) => (p.1 i,p.2 i)) ⁻¹' SetRel.id)).to_hasBasis ?_ ?_
  · intro S hS
    refine ⟨hS.toFinset,trivial,?_⟩
    intro p hp
    simpa [window,SetRel.id] using hp
  · intro W _
    refine ⟨W,W.finite_toSet,?_⟩
    intro p hp
    simpa [window,SetRel.id] using hp

theorem zero_persists (x : Config) (z : Lattice) (h : x z = (0,0)) (k : ℕ) :
    ((automaton : Config → Config)^[k]) x z = (0,0) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [iterate_succ_apply', automaton_apply, ih]
    simp

theorem not_sensitive :
    letI : UniformSpace Alphabet := ⊥
    ¬ (∃ U ∈ 𝓤 Config, ∀ x : Config, ∀ V ∈ 𝓤 Config, ∃ (y : Config) (k : ℕ),
      (x,y)∈V ∧ (((automaton : Config → Config)^[k]) x, ((automaton : Config → Config)^[k]) y) ∉ U) := by
  letI : UniformSpace Alphabet := ⊥
  rintro ⟨U,hU,H⟩
  let B := window_basis Lattice Alphabet
  obtain ⟨W,_,hW⟩ := B.mem_iff.mp hU
  let x : Config := fun _ => (0,0)
  obtain ⟨y,k,hxy,hn⟩ := H x (window W) (B.mem_of_mem trivial)
  apply hn
  apply hW
  intro z hz
  exact (zero_persists x z rfl k).trans
    (zero_persists y z ((hxy z hz).symm) k).symm

def liftBits (f : Lattice → ZMod 2) : Config := fun z => (1,f z)

theorem iterate_lift (f : Lattice → ZMod 2) (k : ℕ) (z : Lattice) :
    ((automaton : Config → Config)^[k]) (liftBits f) z = (1,f (z+k•east)) := by
  induction k generalizing z with
  | zero => simp [liftBits]
  | succ k ih =>
    rw [iterate_succ_apply', automaton_apply, ih, ih]
    simp [add_mul,add_assoc,add_comm]

def point (a b : ℤ) : Lattice := ![a,b]

theorem row_shift (i j : ℕ) :
    point 0 j + i•east = point i j := by
  funext t
  fin_cases t <;> simp [point,east]

def patternBits {n m : ℕ} (p : Fin n × Fin m → ZMod 2) (z : Lattice) : ZMod 2 :=
  if hi : (z 0).toNat < n then
    if hj : (z 1).toNat < m then
      p (⟨(z 0).toNat,hi⟩,⟨(z 1).toNat,hj⟩)
    else 0
  else 0

theorem patternBits_apply {n m : ℕ} (p : Fin n × Fin m → ZMod 2) (i : Fin n) (j : Fin m) :
    patternBits p (point i.val j.val) = p (i,j) := by
  simp [patternBits, point, i.isLt, j.isLt]

def patternConfig {n m : ℕ} (p : Fin n × Fin m → ZMod 2) : Config :=
  liftBits (patternBits p)

theorem patternConfig_injective (n m : ℕ) : Injective (@patternConfig n m) := by
  intro p q h
  funext ij
  obtain ⟨i,j⟩ := ij
  have hh := congrArg (fun x : Config => (x (point i.val j.val)).2) h
  simpa [patternConfig,liftBits,patternBits_apply] using hh

def rows (m : ℕ) : Finset Lattice :=
  (Finset.range m).image (fun j : ℕ => point 0 j)

theorem row_mem {m : ℕ} (j : Fin m) : point 0 j.val ∈ rows m := by
  exact Finset.mem_image.mpr ⟨j.val,Finset.mem_range.mpr j.isLt,rfl⟩

theorem observed {n m : ℕ} (p : Fin n × Fin m → ZMod 2) (i : Fin n) (j : Fin m) :
    ((automaton : Config → Config)^[i.val]) (patternConfig p) (point 0 j.val) = (1,p (i,j)) := by
  rw [patternConfig,iterate_lift,row_shift,patternBits_apply]

end MaskedShift
