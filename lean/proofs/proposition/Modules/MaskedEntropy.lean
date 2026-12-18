import MaskedShift

namespace MaskedShift

open Function Set Filter Dynamics ExpGrowth
open scoped Topology Uniformity SetRel ENNReal

theorem pattern_net (n m : ℕ) :
    IsDynNetIn (automaton : Config → Config) univ (window (rows m)) n
      (Finset.univ.map ⟨patternConfig, patternConfig_injective n m⟩ : Finset Config) := by
  classical
  refine ⟨subset_univ _, ?_⟩
  intro x hx y hy hxy
  obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
  obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
  apply Set.disjoint_left.mpr
  intro z hz hz'
  apply hxy
  congr 1
  funext ij
  obtain ⟨i,j⟩ := ij
  have hp := mem_ball_dynEntourage.mp hz i.val i.isLt
  have hq := mem_ball_dynEntourage.mp hz' i.val i.isLt
  have ep := hp (point 0 j.val) (row_mem j)
  have eq := hq (point 0 j.val) (row_mem j)
  have hh := ep.trans eq.symm
  change ((automaton : Config → Config)^[i.val]) (patternConfig p) (point 0 j.val) =
    ((automaton : Config → Config)^[i.val]) (patternConfig q) (point 0 j.val) at hh
  rw [observed,observed] at hh
  exact congrArg Prod.snd hh

theorem net_bound (n m : ℕ) :
    ((2^m)^n : ℕ∞) ≤ netMaxcard (automaton : Config → Config) univ (window (rows m)) n := by
  classical
  have h := (pattern_net n m).card_le_netMaxcard
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    ZMod.card] at h
  simpa [pow_mul, Nat.mul_comm n m] using h

theorem entropy_lower (m : ℕ) :
    letI : UniformSpace Alphabet := ⊥
    ENNReal.log ((2:ℝ≥0∞)^m) ≤ coverEntropy (automaton : Config → Config) univ := by
  letI : UniformSpace Alphabet := ⊥
  have hW : window (A:=Alphabet) (rows m) ∈ 𝓤 Config :=
    (window_basis Lattice Alphabet).mem_of_mem trivial
  refine le_trans ?_ (netEntropyEntourage_le_coverEntropy (automaton : Config → Config) univ hW)
  rw [← expGrowthSup_pow]
  apply expGrowthSup_monotone
  intro n
  have h := ENat.toENNReal_mono (net_bound n m)
  simpa using h

theorem infinite_entropy :
    letI : UniformSpace Alphabet := ⊥
    coverEntropy (automaton : Config → Config) univ = ⊤ := by
  letI : UniformSpace Alphabet := ⊥
  rw [EReal.eq_top_iff_forall_lt]
  intro r
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (r / Real.log 2)
  have hr : r < (m:ℝ)*Real.log 2 := (div_lt_iff₀ hlog).mp hm
  have h := entropy_lower m
  rw [ENNReal.log_pow, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ENNReal.log_ofReal_of_pos (by norm_num)] at h
  have hh : (↑((m:ℝ)*Real.log 2) : EReal) ≤ coverEntropy (automaton : Config → Config) univ := by
    simpa using h
  exact (EReal.coe_lt_coe_iff.mpr hr).trans_le hh

end MaskedShift
