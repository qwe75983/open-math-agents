import OMAReductions.R_oeis_a294745_R1

-- Credit: @qwe75983
-- First proof on main: @charlesbreeze (#330567).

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

private theorem pos (n m : ℕ) (hm : m ∈ terms n) : 0 < m := by
  induction n with
  | zero => simp [terms] at hm; omega
  | succ n ih =>
    rw [terms, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact (valid _).1
    · exact ih hm

end A294745

theorem OMA.solution : OMA.R_oeis_a294745_R1.H1 := by
  intro n hn
  change 1 ≤ n at hn
  change 0 < a n
  have bound : n - 1 < (terms n).reverse.length := by rw [A294745.len]; omega
  rw [a, if_neg (by omega), List.getD_eq_getElem _ 0 bound]
  exact A294745.pos _ _ (List.mem_reverse.mp (List.getElem_mem bound))
