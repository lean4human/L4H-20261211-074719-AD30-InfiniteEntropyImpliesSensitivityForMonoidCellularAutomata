import Mathlib

open Function Set
open scoped Topology Uniformity SetRel

def wishpool_target_prop : Prop :=
  ∀ (D : ℕ), 2 ≤ D → ∀ (A : Type) [Fintype A] [Monoid A],
    letI : UniformSpace A := ⊥
    let L := Fin D → ℤ
    let X := L → A
    ∀ F : X →* X,
      (∃ (W : Finset L) (rule : (W → A) → A),
        (F : X → X) = fun x z => rule (fun w => x (z + w.val))) →
      Continuous (F : X → X) →
      (∀ (u : L) (x : X), F (fun z => x (z + u)) = fun z => F x (z + u)) →
      Dynamics.coverEntropy (F : X → X) univ = ⊤ →
      ∃ U ∈ 𝓤 X, ∀ x : X, ∀ V ∈ 𝓤 X, ∃ (y : X) (k : ℕ),
        (x, y) ∈ V ∧ ((F : X → X)^[k] x, (F : X → X)^[k] y) ∉ U
