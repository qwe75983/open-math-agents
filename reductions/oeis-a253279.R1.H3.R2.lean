import OMAReductions.R_oeis_a253279_R1

-- Credit: @qwe75983

/-!
# An arithmetic route to the range of A253279

If x occurs, every smaller positive m whose prime support contains that of x
occurs too. At the step that chose x, the smaller m was either used or eligible.
Consequently one unbounded family with finite prime support supplies every
multiple of a fixed M. For each prime p this gives a common bound on the
least cofactors of p, p², p³, ... in the range.

These least cofactors cannot decrease. A stationary value b must be squarefree
and coprime to p. The second hypothesis rules out just such persistence for
b > 1, by asking for occasional strictly cheaper terms. Both hypotheses are
necessary as well. This argument uses no assumptions about visits to corners.
-/

namespace OMA.R_oeis_a253279_R1_H3_R2
open OMA.S_oeis_a253279

/-- Arbitrarily large values supported on one finite set of primes. -/
def H1 : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ B : ℕ, ∃ i ≥ 1, B < a i ∧
    ∀ q : ℕ, q.Prime → q ∣ a i → q ∣ M

/-- If a whole progression with a fixed nontrivial squarefree cofactor occurs,
then a smaller positive cofactor works at arbitrarily high exponents. -/
def H2 : Prop :=
  ∀ p b : ℕ, p.Prime → 1 < b → Squarefree b → p.Coprime b →
    (∀ k : ℕ, ∃ i ≥ 1, a i = p^(k+1) * b) →
    ∀ K : ℕ, ∃ k ≥ K, ∃ c : ℕ, 0 < c ∧ c < b ∧ ∃ i ≥ 1, a i = p^(k+1) * c

theorem necessary (h : OMA.R_oeis_a253279_R1.H3) : H1 ∧ H2 := by
  constructor
  · refine ⟨2, by decide, fun B => ?_⟩
    obtain ⟨i, hi, eq⟩ := h (show 2^(B+1) ∈ Set.Ici (1:ℕ) from Nat.pow_pos (by decide))
    refine ⟨i, hi, ?_, ?_⟩
    · rw [eq]
      exact (Nat.lt_succ_self _).trans Nat.lt_two_pow_self
    intro q hq dv
    rw [eq] at dv
    exact hq.dvd_of_dvd_pow dv
  · intro p b hp hb _ _ _ K
    obtain ⟨i, hi, eq⟩ := h (show p^(K+1) ∈ Set.Ici 1 from Nat.pow_pos hp.pos)
    exact ⟨K, le_rfl, 1, by decide, hb, i, hi, by rwa [mul_one]⟩

private theorem len (n : ℕ) : (build n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build, ih]

private theorem same (l n i : ℕ) (h : l ≤ n) (hi : i < l + 2) :
    (build n).getD i 0 = (build l).getD i 0 := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [build, List.getD_append _ _ _ _ (show i < (build n).length by rw [len]; omega), ih]

private theorem read_at (k i : ℕ) (hi : i < (build k).length) :
    a (i+1) = (build k)[i] := by
  have hl := len k
  change (build (i+1)).getD i 0 = _
  rw [← same _ _ _ (le_max_left (i+1) k) (by omega),
    same _ _ _ (le_max_right (i+1) k) (by omega), List.getD_eq_getElem _ _ hi]

private theorem preset_occurs (m : ℕ) (h1 : 1 ≤ m) (h5 : m ≤ 5) :
    ∃ i ≥ 1, a i = m := by
  have step (j : ℕ) : a (j+3) = OMA.S_oeis_a253279.next (build j) := by
    change (build (j+3)).getD (j+2) 0 = _
    rw [same (j+1) (j+3) _ (by omega) (by omega), build,
      List.getD_eq_getElem _ _ (by simp [len]),
      List.getElem_append_right (by rw [len])]
    simp [len]
  interval_cases m
  · exact ⟨1, by decide, (read_at 0 0 (by decide)).trans rfl⟩
  · exact ⟨2, by decide, (read_at 0 1 (by decide)).trans rfl⟩
  · exact ⟨1+3, by decide, (step 1).trans (by simp [OMA.S_oeis_a253279.next, len, preset])⟩
  · exact ⟨3+3, by decide, (step 3).trans (by simp [OMA.S_oeis_a253279.next, len, preset])⟩
  · exact ⟨5+3, by decide, (step 5).trans (by simp [OMA.S_oeis_a253279.next, len, preset])⟩

/-- The range is downward closed in value when prime support grows. -/
theorem force {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (lt : m < a n)
    (supp : ∀ p : ℕ, p.Prime → p ∣ a n → p ∣ m) : ∃ i ≥ 1, a i = m := by
  by_cases low : m ≤ 5
  · exact preset_occurs m hm low
  suffices ∀ j, a n ∈ build j → ∃ i ≥ 1, a i = m by
    apply this n
    unfold a
    rw [List.getD_eq_getElem _ _ (show n-1 < (build n).length by rw [len]; omega)]
    exact List.getElem_mem _
  intro j
  induction j with
  | zero =>
    intro h
    simp [build] at h
    omega
  | succ j ih =>
    rw [build, List.mem_append, List.mem_singleton]
    rintro (old | now)
    · exact ih old
    have e : preset ((build j).length + 1) = 0 := by
      by_contra b
      rw [OMA.S_oeis_a253279.next, if_pos b] at now
      unfold preset at now
      split_ifs at now <;> omega
    let S : Set ℕ :=
      {m | 0 < m ∧ m ∉ build j ∧ m ≠ 3 ∧ m ≠ 4 ∧ m ≠ 5 ∧
        ∀ q : ℕ, 1 ≤ q → q ≠ (build j).length + 1 → Adj (pos q) (pos ((build j).length + 1)) →
          val (build j) q ≠ 0 → 1 < Nat.gcd m (val (build j) q)}
    have eq : a n = sInf S := by
      rw [now, OMA.S_oeis_a253279.next, if_neg (not_not.mpr e)]
    have hne : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at eq
      omega
    have hx : a n ∈ S := eq.symm ▸ Nat.sInf_mem hne
    by_cases used : m ∈ build j
    · obtain ⟨i, b, rfl⟩ := List.mem_iff_getElem.mp used
      exact ⟨i+1, by omega, read_at _ _ b⟩
    exfalso
    apply Nat.not_le.mpr lt
    rw [eq]
    apply Nat.sInf_le
    refine ⟨hm, used, by omega, by omega, by omega, ?_⟩
    intro q hq ne ad nz
    have hg := hx.2.2.2.2.2 q hq ne ad nz
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
    have pm := supp p hp (dvd_trans hpg (Nat.gcd_dvd_left _ _))
    have pv := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    exact hp.one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd pm pv))

private theorem lower_power {p k j c : ℕ} (hp : p.Prime) (kj : k ≤ j) (hc : 0 < c)
    (mem : ∃ i ≥ 1, a i = p^(j+1)*c) : ∃ i ≥ 1, a i = p^(k+1)*c := by
  rcases kj.eq_or_lt with rfl | h
  · exact mem
  obtain ⟨i, hi, eq⟩ := mem
  have lt : p^(k+1)*c < a i := by
    rw [eq]
    exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hp.one_lt (by omega)) hc
  apply force (Nat.mul_pos (Nat.pow_pos hp.pos) hc) hi lt
  intro q hq dv
  rw [eq] at dv
  rcases hq.dvd_mul.mp dv with qp | qc
  · exact dvd_mul_of_dvd_left (dvd_pow (hq.dvd_of_dvd_pow qp) (Nat.succ_ne_zero k)) _
  exact dvd_mul_of_dvd_right qc _

/-- At the first exponent that actually needs the optimal uniform bound,
any later exponent needs that same cofactor. One cheaper term then suffices. -/
private theorem pure (h1 : H1) (h2 : H2) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ∃ i ≥ 1, a i = p^(k+1) := by
  classical
  let covers := fun b : ℕ => ∀ j : ℕ, ∃ c : ℕ, 0 < c ∧ c ≤ b ∧ ∃ i ≥ 1, a i = p^(j+1)*c
  have exists_bound : ∃ b, covers b := by
    obtain ⟨M, hM, hits⟩ := h1
    refine ⟨M, fun j => ⟨M, hM, le_rfl, ?_⟩⟩
    obtain ⟨i, hi, lt, s⟩ := hits (p^(j+1)*M)
    exact force (Nat.mul_pos (Nat.pow_pos hp.pos) hM) hi lt
      (fun q hq dv => dvd_mul_of_dvd_right (s q hq dv) _)
  let b := Nat.find exists_bound
  have cov : covers b := Nat.find_spec exists_bound
  obtain ⟨c, hc, cb, mem⟩ := cov k
  by_cases small : b ≤ 1
  · simpa [show c = 1 by omega] using mem
  have stuck : ∃ K : ℕ, ∀ c : ℕ, 0 < c → c < b → ¬ ∃ i ≥ 1, a i = p^(K+1)*c := by
    by_contra! h
    have cheaper : covers (b-1) := by
      intro j
      obtain ⟨d, hd, db, m⟩ := h j
      exact ⟨d, hd, by omega, m⟩
    exact (Nat.not_le_of_gt (by omega : b-1 < b)) (Nat.find_min' exists_bound cheaper)
  obtain ⟨K, hK⟩ := stuck
  have ray : ∀ j : ℕ, ∃ i ≥ 1, a i = p^(j+1)*b := by
    intro j
    obtain ⟨d, hd, db, m⟩ := cov (max j K)
    have e : d = b := db.eq_or_lt.resolve_right fun lt =>
      hK d hd lt (lower_power hp (le_max_right j K) hd m)
    subst d
    exact lower_power hp (le_max_left j K) hd m
  have strip : ∀ q d : ℕ, q.Prime → b = q*d → q ∣ p^(K+1)*d → False := by
    intro q d hq e dv
    have hd : 0 < d := Nat.pos_of_ne_zero (by intro z; rw [z, mul_zero] at e; omega)
    have lt : d < b := by rw [e]; simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hd
    obtain ⟨i, hi, eq⟩ := ray K
    apply hK d hd lt
    apply force (Nat.mul_pos (Nat.pow_pos hp.pos) hd) hi
      (show p^(K+1)*d < a i by rw [eq]; exact Nat.mul_lt_mul_of_pos_left lt (Nat.pow_pos hp.pos))
    intro r hr rd
    rw [eq, e, mul_left_comm _ q d] at rd
    rcases hr.dvd_mul.mp rd with rq | rb
    · rwa [(Nat.prime_dvd_prime_iff_eq hr hq).mp rq]
    exact rb
  have sq : Squarefree b := by
    rw [Nat.squarefree_iff_prime_squarefree]
    rintro q hq ⟨d, e⟩
    rw [mul_assoc] at e
    exact strip q _ hq e (dvd_mul_of_dvd_right (Nat.dvd_mul_right q d) _)
  have co : p.Coprime b := by
    rw [hp.coprime_iff_not_dvd]
    rintro ⟨d, e⟩
    exact strip p d hp e (dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero K)) _)
  obtain ⟨j, kj, d, hd, db, m⟩ := h2 p b hp (by omega) sq co ray K
  exact (hK d hd db (lower_power hp kj hd m)).elim

theorem main : H1 → H2 → OMA.R_oeis_a253279_R1.H3 := by
  intro h1 h2 m hm
  change 1 ≤ m at hm
  by_cases low : m ≤ 5
  · exact preset_occurs m hm low
  obtain ⟨p, hp, pm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨i, hi, eq⟩ := pure h1 h2 p hp m
  have lt : m < a i := by
    rw [eq]
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.one_lt)
  apply force hm hi lt
  intro q hq qx
  rw [eq] at qx
  rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow qx)]
  exact pm

end OMA.R_oeis_a253279_R1_H3_R2
