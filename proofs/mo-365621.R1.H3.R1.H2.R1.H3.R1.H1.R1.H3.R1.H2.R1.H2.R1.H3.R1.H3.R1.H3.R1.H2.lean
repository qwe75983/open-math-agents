import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

-- Credit: @bigdegenenergy
-- Credit: @qwe75983

/-!
# Recovering a sum from its harmonic partial sums

At each successor the new weighted term cancels its denominator.
The extra copy of the preceding partial sum cancels against the outer sum.
-/

private theorem recover_sum (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), f k) =
      ((n + 1 : ℕ) : ℝ) * (∑ k ∈ Finset.Icc 1 (n + 1), f k / k) -
        ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j, f k / k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 1 ≤ n + 1 + 1 := by omega
    have hc : ((n + 1 + 1 : ℕ) : ℝ) * (f (n + 1 + 1) / ↑(n + 1 + 1 : ℕ)) =
        f (n + 1 + 1) := by field_simp
    rw [Finset.sum_Icc_succ_top h, Finset.sum_Icc_succ_top h,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)
        (fun j => ∑ k ∈ Finset.Icc 1 j, f k / k), ih, mul_add, hc,
      Nat.cast_succ (n + 1)]
    ring

theorem OMA.solution : OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro Y hY
  obtain _ | n := Y
  · omega
  · exact recover_sum (fun k => (-1 : ℝ) ^ ArithmeticFunction.cardFactors k) n
