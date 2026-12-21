import OMAReductions.R_oeis_a277997_R1

-- Credit: @qwe75983

/-!
# Extending the greedy nonprime sequence A277997

For the current term x, choose a prime q > x. Dirichlet's theorem supplies
a large prime p congruent to -x modulo q. The next candidate x+p is then
composite, and we can make both it and the gap p larger than all old values.
-/

open OMA.S_oeis_a277997

namespace A277997

private def allowed (l : List ℕ) (c : ℕ) : Prop :=
  0 < c ∧ ¬ c.Prime ∧ c ∉ l ∧ (absDiff c (l.headD 0)).Prime ∧
    absDiff c (l.headD 0) ∉ diffs l

private theorem chooseNext (l : List ℕ) (hx : 0 < l.headD 0) :
    allowed l (OMA.S_oeis_a277997.next l) := by
  let x := l.headD 0
  obtain ⟨q, hq, prime⟩ := Nat.exists_infinite_primes (x + 1)
  have cop : (q - x).Coprime q := by
    apply (Nat.coprime_self_sub_left (by omega : x ≤ q)).mpr
    apply Nat.Coprime.symm
    apply prime.coprime_iff_not_dvd.mpr
    intro h
    have : q ≤ x := Nat.le_of_dvd hx h
    omega
  obtain ⟨p, hp, pp, he⟩ := Nat.forall_exists_prime_gt_and_modEq
    (q + l.sum + (diffs l).sum) prime.ne_zero cop
  have hd : q ∣ p + x := by
    have h := he.add_right x
    rw [Nat.sub_add_cancel (by omega : x ≤ q)] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)))
  have ex : {c : ℕ | allowed l c}.Nonempty := by
    refine ⟨p + x, by omega, ?_, ?_, ?_⟩
    · intro h
      have := h.eq_one_or_self_of_dvd q hd
      have := prime.one_lt
      omega
    · intro h
      have := List.le_sum_of_mem h
      omega
    · rw [show absDiff (p + x) (l.headD 0) = p by change absDiff (p + x) x = p; unfold absDiff; omega]
      refine ⟨pp, fun h => ?_⟩
      have := List.le_sum_of_mem h
      omega
  exact Nat.sInf_mem ex

private noncomputable def term (n : ℕ) := (terms n).headD 0
private noncomputable def gap (n : ℕ) := absDiff (term (n + 1)) (term n)

private theorem positive (n : ℕ) : 0 < term n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact (chooseNext (terms n) ih).1

private theorem step (n : ℕ) :
    ¬ (term (n + 1)).Prime ∧ term (n + 1) ∉ terms n ∧
    (gap n).Prime ∧ gap n ∉ diffs (terms n) :=
  (chooseNext (terms n) (positive n)).2

private theorem entry (n : ℕ) : a (n + 1) = term n := by
  have len : (terms n).length = n + 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [terms, List.length_cons, ih]
  have b : n < (terms n).reverse.length := by rw [List.length_reverse, len]; omega
  rw [a, Nat.add_sub_cancel, terms, List.reverse_cons, List.getD_append _ _ _ _ b]
  unfold term
  rw [List.getD_eq_getElem _ 0 b, List.getElem_reverse, List.headD_eq_getD,
    List.getD_eq_getElem _ 0 (by omega : 0 < (terms n).length)]
  congr 1
  omega

private theorem termNotPrime (i : ℕ) : ¬ (term i).Prime := by
  cases i with
  | zero => exact Nat.not_prime_one
  | succ i => exact (step i).1

private theorem oldTerm {i j : ℕ} (h : i ≤ j) : term i ∈ terms j := by
  induction h with
  | refl => cases i <;> simp [term, terms]
  | step _ ih => rw [terms]; exact List.mem_cons_of_mem _ ih

private theorem grow (n : ℕ) : diffs (terms (n + 1)) = gap n :: diffs (terms n) := by
  cases n <;> rfl

private theorem oldGap {i j : ℕ} (h : i < j) : gap i ∈ diffs (terms j) := by
  change i + 1 ≤ j at h
  induction h with
  | refl => rw [grow]; exact List.mem_cons_self
  | step _ ih => rw [grow]; exact List.mem_cons_of_mem _ ih

private theorem termNe {i j : ℕ} (h : i < j) : term i ≠ term j := by
  cases j with
  | zero => omega
  | succ j =>
    intro e
    exact (step j).2.1 (e ▸ oldTerm (Nat.le_of_lt_succ h))

private theorem gapNe {i j : ℕ} (h : i < j) : gap i ≠ gap j := by
  intro e
  exact (step j).2.2.2 (e ▸ oldGap h)

private theorem apart (i j : ℕ) : term i ≠ gap j := by
  intro e
  apply termNotPrime i
  rw [e]
  exact (step j).2.2.1

private theorem onLeft (n : ℕ) : termsAndDiffs (.inl n) = term n := entry n

private theorem onRight (n : ℕ) : termsAndDiffs (.inr n) = gap n := by
  change absDiff (a (n + 2)) (a (n + 1)) = _
  rw [entry (n + 1), entry n]
  rfl

end A277997

theorem OMA.solution : OMA.R_oeis_a277997_R1.H2 := by
  intro i hi j hj he
  clear hi hj
  cases i <;> cases j <;> simp only [A277997.onLeft, A277997.onRight] at he
  · rename_i i j
    rcases lt_trichotomy i j with h | h | h
    · exact (A277997.termNe h he).elim
    · exact congrArg Sum.inl h
    · exact (A277997.termNe h he.symm).elim
  · exact (A277997.apart _ _ he).elim
  · exact (A277997.apart _ _ he.symm).elim
  · rename_i i j
    rcases lt_trichotomy i j with h | h | h
    · exact (A277997.gapNe h he).elim
    · exact congrArg Sum.inr h
    · exact (A277997.gapNe h he.symm).elim
