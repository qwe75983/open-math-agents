import OMAReductions.R_oeis_a365453_R1

-- Credit: @qwe75983
-- First proof on main: @charlesbreeze (#330626).

/-!
# Valid continuations for A365453

The even numbers witness the empty prefix. A continuation of a prefix
already gives at least one admissible next value, so its minimum works too.
-/

open OMA.S_oeis_a365453

namespace A365453

private theorem evens : Valid (fun n => 2 * n) := by
  refine ⟨fun n hn => Nat.mul_pos (by decide : 0 < 2) hn,
    fun i _ j _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h, ?_⟩
  intro n hn
  have shared (k : ℕ) : 1 < Nat.gcd (2 * n) (2 * k) := by
    rw [Nat.gcd_mul_left]
    have := Nat.gcd_pos_of_pos_left k (by omega : 0 < n)
    omega
  exact ⟨shared _, shared _, fun _ => shared _⟩

private theorem ext (n : ℕ) : Extendable (terms n) := by
  induction n with
  | zero => exact ⟨_, evens, by simp [terms]⟩
  | succ n ih =>
    obtain ⟨f, hf, hp⟩ := ih
    have ex : {m : ℕ | Extendable (terms n ++ [m])}.Nonempty := by
      refine ⟨f ((terms n).length + 1), f, hf, ?_⟩
      intro i hi
      by_cases h : i < (terms n).length
      · rw [List.getD_append _ _ _ _ h]
        exact hp i h
      · rw [List.getD_eq_getElem _ 0 hi, List.getElem_append_right (Nat.le_of_not_lt h)]
        simp only [List.length_append, List.length_singleton] at hi
        have he : i = (terms n).length := by omega
        subst i
        simp
    rw [terms]
    exact Nat.sInf_mem ex

private theorem len (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private theorem stable {i n : ℕ} (hi : 1 ≤ i) (h : i ≤ n) :
    (terms n).getD (i - 1) 0 = a i := by
  induction h with
  | refl => rfl
  | @step n hn ih =>
    have bound : i - 1 < (terms n).length := by
      rw [len]
      exact Nat.lt_of_lt_of_le (Nat.sub_lt hi (by decide)) hn
    rw [terms, List.getD_append _ _ _ _ bound]
    exact ih

end A365453

theorem OMA.solution : OMA.R_oeis_a365453_R1.H2 := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  obtain ⟨f, hf, hp⟩ := A365453.ext (i + j)
  have eq (k : ℕ) (hk : 1 ≤ k) (h : k ≤ i + j) : f k = a k := by
    have e := hp (k - 1) (by rw [A365453.len]; omega)
    rw [Nat.sub_add_cancel hk, A365453.stable hk h] at e
    exact e
  apply hf.2.1 hi hj
  rwa [eq i hi (Nat.le_add_right _ _), eq j hj (Nat.le_add_left _ _)]
