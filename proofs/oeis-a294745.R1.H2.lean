import OMAReductions.R_oeis_a294745_R1

-- Credit: @qwe75983
-- First proof on main: @charlesbreeze (#330556).

/-!
# The greedy triangular gaps of A294745

A triangular number above the sum of both lists is a fresh gap. Adding
it to the current head gives a fresh term, so the minimum is attained.
-/

open OMA.S_oeis_a294745

namespace A294745

private theorem valid (l : List ℕ) :
    0 < OMA.S_oeis_a294745.next l ∧ OMA.S_oeis_a294745.next l ∉ l := by
  let j := l.sum + (diffs l).sum + 1
  let d := j * (j + 1) / 2
  have h : j ≤ d := by
    have hh : j * 2 ≤ j * (j + 1) := Nat.mul_le_mul_left _ (by unfold j; omega)
    unfold d
    omega
  have big : l.sum < d ∧ (diffs l).sum < d := by unfold j at h; omega
  have ex : {m : ℕ | 0 < m ∧ m ∉ l ∧ IsTri (Nat.dist m (l.headD 0)) ∧
      Nat.dist m (l.headD 0) ∉ diffs l}.Nonempty := by
    refine ⟨l.headD 0 + d, by omega, fun hm => ?_, ?_⟩
    · have := List.le_sum_of_mem hm
      omega
    · rw [show Nat.dist (l.headD 0 + d) (l.headD 0) = d by unfold Nat.dist; omega]
      exact ⟨⟨j, rfl⟩, fun hm => (Nat.not_le_of_lt big.2) (List.le_sum_of_mem hm)⟩
  exact ⟨(Nat.sInf_mem ex).1, (Nat.sInf_mem ex).2.1⟩

private theorem len (n : ℕ) : (terms n).reverse.length = n + 1 := by
  rw [List.length_reverse]
  induction n with
  | zero => rfl
  | succ n ih => rw [terms, List.length_cons, ih]

private theorem unique (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => simp [terms]
  | succ n ih => rw [terms, List.nodup_cons]; exact ⟨(valid _).2, ih⟩

-- Every term can be read from the same long history.
private theorem stable {i n : ℕ} (h : i ≤ n) :
    (terms n).reverse.getD (i - 1) 0 = (terms i).reverse.getD (i - 1) 0 := by
  induction h with
  | refl => rfl
  | @step n hn ih =>
    have bound : i - 1 < (terms n).reverse.length := by rw [len]; exact Nat.lt_succ_of_le ((Nat.sub_le i 1).trans hn)
    rw [terms, List.reverse_cons, List.getD_append _ _ _ _ bound]
    exact ih

end A294745

theorem OMA.solution : OMA.R_oeis_a294745_R1.H2 := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  let k := i + j
  have hi' : i ≤ k := Nat.le_add_right _ _
  have hj' : j ≤ k := Nat.le_add_left _ _
  have bi : i - 1 < (terms k).reverse.length := by rw [A294745.len]; omega
  have bj : j - 1 < (terms k).reverse.length := by rw [A294745.len]; omega
  rw [a, if_neg (by omega), a, if_neg (by omega), ← A294745.stable hi', ← A294745.stable hj',
    List.getD_eq_getElem _ 0 bi, List.getD_eq_getElem _ 0 bj] at he
  have := (List.nodup_reverse.mpr (A294745.unique k)).getElem_inj_iff.mp he
  omega
