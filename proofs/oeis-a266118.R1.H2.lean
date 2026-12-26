import OMAReductions.R_oeis_a266118_R1

-- Credit: @Cameron-Lyons
-- Shorter proof below.
-- Credit: @qwe75983
-- First proof on main: @charlesbreeze (#333125).

/-!
# Fresh factorial multiples in A266117

At base b+1, the unprocessed quotient x satisfies x b! = m n!.
For b < n the digit is zero. At b = n only m is left, which fits
in one digit. Thus a large factorial is always an admissible next term.
-/

open OMA.S_oeis_a266118

namespace A266118

private theorem singleDigit {m n : ℕ} (hm : m ≤ n) (hn : 1 ≤ n) :
    Good (m * n.factorial) := by
  intro d hd
  have zero (f b : ℕ) : fdigAux f b 0 = [] := by cases f <;> simp [fdigAux]
  have aux (f b x : ℕ) (hb : b ≤ n) (h : x * b.factorial = m * n.factorial) :
      (fdigAux f (b + 1) x).count d ≤ 1 := by
    induction f generalizing b x with
    | zero => simp [fdigAux]
    | succ f ih =>
      by_cases hx : x = 0
      · rw [hx, zero]; simp
      rw [fdigAux, if_neg hx]
      rcases hb.eq_or_lt with e | lt
      · subst b
        have he : x = m := Nat.mul_right_cancel (Nat.factorial_pos _) h
        rw [Nat.div_eq_of_lt (by omega : x < n + 1), zero]
        exact List.count_le_length
      · have hdvd : b + 1 ∣ x := by
          apply Nat.dvd_of_mul_dvd_mul_right (Nat.factorial_pos b)
          rw [h, ← Nat.factorial_succ]
          exact dvd_mul_of_dvd_right (Nat.factorial_dvd_factorial lt) _
        rw [Nat.mod_eq_zero_of_dvd hdvd, List.count_cons_of_ne (Ne.symm hd)]
        apply ih (b + 1) _ lt
        rw [Nat.factorial_succ, ← Nat.mul_assoc, Nat.div_mul_cancel hdvd, h]
  exact aux _ 1 _ hn (by simp)

private theorem fresh (l : List ℕ) : OMA.S_oeis_a266118.next l ∉ l := by
  let n := l.sum + l.headD 0 + 1
  have big : l.sum < n.factorial :=
    Nat.lt_of_lt_of_le (by unfold n; omega : l.sum < n) (Nat.self_le_factorial n)
  have ex : {k : ℕ | 0 < k ∧ k ∉ l ∧ Good (l.headD 0 * k)}.Nonempty :=
    ⟨n.factorial, Nat.factorial_pos _, fun h => (Nat.not_le_of_lt big) (List.le_sum_of_mem h),
      singleDigit (by unfold n; omega) (by unfold n; omega)⟩
  exact (Nat.sInf_mem ex).2.1

private theorem earlier {i n : ℕ} (h : i ≤ n) :
    (terms i).headD 0 ∈ terms n := by
  induction h with
  | refl => cases i <;> simp [terms]
  | step _ ih => rw [terms]; exact List.mem_cons_of_mem _ ih

private theorem different {i j : ℕ} (h : i < j) :
    (terms i).headD 0 ≠ (terms j).headD 0 := by
  cases j with
  | zero => omega
  | succ j =>
    rw [terms, List.headD_cons]
    intro eq
    exact fresh (terms j) (eq ▸ earlier (Nat.le_of_lt_succ h))

end A266118

theorem OMA.solution : OMA.R_oeis_a266118_R1.H2 := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  unfold a at he
  rcases lt_trichotomy (i - 1) (j - 1) with h | h | h
  · exact (A266118.different h he).elim
  · omega
  · exact (A266118.different h he.symm).elim
