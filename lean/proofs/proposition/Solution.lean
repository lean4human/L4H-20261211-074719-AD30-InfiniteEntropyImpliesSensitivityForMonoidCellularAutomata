import Target
import MaskedEntropy

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hs := h 2 (by decide) MaskedShift.Alphabet MaskedShift.automaton
    MaskedShift.finite_rule MaskedShift.continuous_automaton MaskedShift.commutes
    MaskedShift.infinite_entropy
  exact MaskedShift.not_sensitive hs
