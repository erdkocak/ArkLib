import ProximityPrize.SubmissionLower.BCHKSList6399
import ProximityPrize.SubmissionLower.JohnsonFamily

namespace ProximityPrize.SubmissionLower

open ProximityPrize.Benchmark
open scoped NNReal

noncomputable def bchksRadius6400 : ℝ≥0 :=
  (307121 : ℝ≥0) / 1048576

def bchksErrors6400 : ℕ := 76780

def bchksListBound6400 : ℕ := 2 ^ 56

private lemma bchks6400_alphabet_card_ge :
    1000000000000 ≤
      Fintype.card
        (Fin 2 → Fin IRSProfile.interleaving → IRSProfile.Field) := by
  let f : IRSProfile.Field ↪
      (Fin 2 → Fin IRSProfile.interleaving → IRSProfile.Field) :=
    ⟨fun a _ _ => a, by
      intro a b h
      have hab := congrFun (congrFun h (0 : Fin 2))
        (0 : Fin IRSProfile.interleaving)
      simpa using hab⟩
  have hfield :
      1000000000000 ≤ Fintype.card IRSProfile.Field := by
    have h := bchksBadBudget_lt_field
    norm_num [bchksBadBudget] at h ⊢
    omega
  exact hfield.trans (Fintype.card_le_of_injective f.injective)

private lemma bchksRadius6400_le_finite_johnson :
    (bchksRadius6400 : ℝ) ≤
      JohnsonBound.Jqℓ
        (Fintype.card
          (Fin 2 → Fin IRSProfile.interleaving → IRSProfile.Field) : ℚ)
        (bchksListBound6400 : ℚ)
        ((131073 : ℚ) / 262144) := by
  let q : ℚ :=
    Fintype.card
      (Fin 2 → Fin IRSProfile.interleaving → IRSProfile.Field)
  let L : ℚ := bchksListBound6400
  let d : ℚ := (131073 : ℚ) / 262144
  have hq_nat := bchks6400_alphabet_card_ge
  have hq : (1000000000000 : ℚ) ≤ q := by
    exact_mod_cast hq_nat
  have hq_pos : (0 : ℚ) < q := lt_of_lt_of_le (by norm_num) hq
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hqm1_pos : (0 : ℚ) < q - 1 := by linarith
  have hL_pos : (0 : ℚ) < L := by
    norm_num [L, bchksListBound6400]
  have hd_nonneg : (0 : ℚ) ≤ d := by
    norm_num [d]
  have hlf_nonneg : (0 : ℚ) ≤ (L - 1) / L := by
    apply div_nonneg
    · norm_num [L, bchksListBound6400]
    · exact hL_pos.le
  have ht_nonneg : (0 : ℚ) ≤ ((L - 1) / L) * d :=
    mul_nonneg hlf_nonneg hd_nonneg
  have hfrac_ge : (1 : ℚ) ≤ q / (q - 1) := by
    rw [le_div_iff₀ hqm1_pos]
    linarith
  have hfrac_le :
      q / (q - 1) ≤
        (1000000000000 : ℚ) / 999999999999 := by
    rw [div_le_div_iff₀ hqm1_pos (by norm_num : (0 : ℚ) < 999999999999)]
    nlinarith
  have hinv :
      (1 : ℚ) / q ≤ 1 / 1000000000000 := by
    rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℚ) < 1000000000000)]
    simpa using hq
  have houterQ :
      (999999999999 : ℚ) / 1000000000000 ≤ 1 - 1 / q := by
    nlinarith
  have houter :
      (((999999999999 : ℚ) / 1000000000000 : ℚ) : ℝ) ≤
        ((1 - 1 / q : ℚ) : ℝ) := by
    exact_mod_cast houterQ
  let R : ℚ := 1 - q / (q - 1) * ((L - 1) / L) * d
  have hR_nonneg : (0 : ℚ) ≤ R := by
    have hprod :
        q / (q - 1) * (((L - 1) / L) * d) ≤
          ((1000000000000 : ℚ) / 999999999999) *
            (((L - 1) / L) * d) :=
      mul_le_mul_of_nonneg_right hfrac_le ht_nonneg
    have hconst :
        ((1000000000000 : ℚ) / 999999999999) *
            (((L - 1) / L) * d) ≤ 1 := by
      norm_num [L, d, bchksListBound6400]
    dsimp only [R]
    exact sub_nonneg.mpr (hprod.trans hconst)
  have hR_upper :
      R ≤ ((707105 : ℚ) / 1000000) ^ 2 := by
    have hprod :
        (((L - 1) / L) * d) ≤
          q / (q - 1) * (((L - 1) / L) * d) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hfrac_ge ht_nonneg
    calc
      R ≤ 1 - ((L - 1) / L) * d := by
        dsimp only [R]
        exact sub_le_sub_left hprod 1
      _ ≤ ((707105 : ℚ) / 1000000) ^ 2 := by
        norm_num [L, d, bchksListBound6400]
  have hR_nonneg_real : (0 : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast hR_nonneg
  have hR_upper_real :
      (R : ℝ) ≤ ((707105 : ℝ) / 1000000) ^ 2 := by
    exact_mod_cast hR_upper
  have hsqrt :
      Real.sqrt (R : ℝ) ≤ (707105 : ℝ) / 1000000 := by
    have hsquare := Real.sq_sqrt hR_nonneg_real
    have hsnonneg := Real.sqrt_nonneg (R : ℝ)
    nlinarith
  have hsecond :
      (1 : ℝ) - (707105 : ℝ) / 1000000 ≤
        1 - Real.sqrt (R : ℝ) := by
    linarith
  rw [JohnsonBound.Jqℓ_eq_mul_one_sub_sqrt hq_ne]
  change
    (307121 : ℝ) / 1048576 ≤
      ((1 - 1 / q : ℚ) : ℝ) *
        (1 - Real.sqrt (R : ℝ))
  calc
    (307121 : ℝ) / 1048576 ≤
        (((999999999999 : ℚ) / 1000000000000 : ℚ) : ℝ) *
          (1 - (707105 : ℝ) / 1000000) := by
      norm_num
    _ ≤ ((1 - 1 / q : ℚ) : ℝ) *
          (1 - (707105 : ℝ) / 1000000) := by
      exact mul_le_mul_of_nonneg_right houter (by norm_num)
    _ ≤ ((1 - 1 / q : ℚ) : ℝ) *
          (1 - Real.sqrt (R : ℝ)) := by
      apply mul_le_mul_of_nonneg_left hsecond
      have houter_nonnegQ : (0 : ℚ) ≤ 1 - 1 / q := by
        have : (1 : ℚ) / q ≤ 1 := by
          exact hinv.trans (by norm_num)
        linarith
      exact_mod_cast houter_nonnegQ

set_option maxRecDepth 100000 in
theorem bchks6400_lambda_le :
    Code.Lambda BCHKS6399SquaredCode (bchksRadius6400 : ℝ) ≤
      (bchksListBound6400 : ℕ∞) := by
  have hJ := CodingTheory.johnson_bound_lambda_le_ell
    BCHKS6399SquaredCode bchksListBound6400
      (by norm_num [bchksListBound6400] : 1 ≤ bchksListBound6400)
  dsimp only at hJ
  rw [bchks6399_squaredCode_minDistance] at hJ
  norm_num [IRSProfile.Index] at hJ
  exact (Code.Lambda_mono bchksRadius6400_le_finite_johnson).trans hJ

end ProximityPrize.SubmissionLower
