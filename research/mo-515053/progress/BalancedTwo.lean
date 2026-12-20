import Mathlib
/-!
The balanced fifth-power equation with pair sums -2 and 3.
The Pell form is 3Y² - 2X² = 43. No bound on the coordinates.
-/
open scoped NumberTheorySymbols
namespace BalancedTwo
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def run (a b x y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (x,y)
  | n+1 =>
    let z := run a b x y n
    (a*z.1+3*b*z.2, 2*b*z.1+a*z.2)

def Seed (x y : ℤ) : Prop := (x=4 ∧ y=5) ∨ (x=10 ∧ y=9)

theorem reduce_pell (X Y : ℤ) (hx : 0<X) (hy : 0<Y) (hn : 3*Y^2-2*X^2=43) :
    ∃ x y : ℤ, ∃ n : ℕ, Seed x y ∧ run 5 2 x y n = (X,Y) := by
  by_cases h : Y ≤ 18
  · have hb : X ≤ 22 := by nlinarith
    have hs : Seed X Y := by
      unfold Seed
      revert hn
      have hu : ∀ x y : Fin 23, 3*(y.val:ℤ)^2-2*(x.val:ℤ)^2=43 →
          (x.val=4 ∧ y.val=5) ∨ (x.val=10 ∧ y.val=9) := by decide +kernel
      have hh := hu ⟨X.toNat,by omega⟩ ⟨Y.toNat,by omega⟩
      dsimp only at hh
      rw [Int.toNat_of_nonneg hx.le,Int.toNat_of_nonneg hy.le] at hh
      omega
    exact ⟨X,Y,0,hs,rfl⟩
  have hu : 0 < 5*X-6*Y := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ 6*Y-5*X by omega) (show 0 ≤ 6*Y+5*X by omega)]
  have hv : 0 < 5*Y-4*X := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ 4*X-5*Y by omega) (show 0 ≤ 4*X+5*Y by omega)]
  have hv' : 5*Y-4*X < Y := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ Y-X by omega) (show 0 ≤ Y+X by omega)]
  obtain ⟨x,y,n,hs,hr⟩ := reduce_pell (5*X-6*Y) (5*Y-4*X) hu hv (by linear_combination hn)
  refine ⟨x,y,n+1,hs,?_⟩
  rw [run,hr]
  dsimp
  congr 1 <;> ring
termination_by Y.toNat
decreasing_by omega

theorem twice (a b x y : ℤ) (n : ℕ) (hn : a^2-6*b^2=1) :
    run a b x y (2*n) = run (2*a^2-1) (2*a*b) x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, run,run,ih,run]
    dsimp
    congr 1
    · linear_combination -(run (2*a^2-1) (2*a*b) x y n).1 * hn
    · linear_combination -(run (2*a^2-1) (2*a*b) x y n).2 * hn


def cf (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 =>
    let z := cf a b n
    (a*z.1+6*b*z.2,b*z.1+a*z.2)

theorem shift (a b x y : ℤ) (n k : ℕ) :
    run a b x y (n+k) =
    ((cf a b k).1*(run a b x y n).1 + 3*(cf a b k).2*(run a b x y n).2,
     2*(cf a b k).2*(run a b x y n).1 + (cf a b k).1*(run a b x y n).2) := by
  induction k with
  | zero => simp [cf]
  | succ k ih =>
    rw [← Nat.add_assoc,run,ih,cf]
    dsimp
    congr 1 <;> ring

theorem stretch (a b x y : ℤ) (k n : ℕ) :
    run a b x y (k*n) = run (cf a b k).1 (cf a b k).2 x y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,shift,ih,run]

theorem period (x y m : ℤ) (k n : ℕ) (hk : 0 < k)
    (h : (cf 5 2 k).1 ≡ 1 [ZMOD m] ∧ (cf 5 2 k).2 ≡ 0 [ZMOD m]) :
    (run 5 2 x y n).1 ≡ (run 5 2 x y (n%k)).1 [ZMOD m] ∧
    (run 5 2 x y n).2 ≡ (run 5 2 x y (n%k)).2 [ZMOD m] := by
  by_cases hn : n < k
  · rw [Nat.mod_eq_of_lt hn]; exact ⟨.refl _,.refl _⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
  rw [Nat.add_comm k j,shift,Nat.add_mod_right]
  obtain ⟨h1,h2⟩ := period x y m k j hk h
  constructor
  · simpa using (h.1.mul h1).add (((Int.ModEq.refl 3).mul h.2).mul h2)
  · simpa using (((Int.ModEq.refl 2).mul h.2).mul h1).add (h.1.mul h2)
termination_by n
decreasing_by omega

def valid (m : ℕ) (r : ℤ × ℤ) : Prop :=
  (∃ z : Fin m, (2*((z.val:ℤ)^2+1)) % m = r.1 % m) ∧
  (∃ z : Fin m, ((z.val:ℤ)^2+9) % m = (2*r.2) % m)

theorem check (x y X Y w z : ℤ) (n m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hp : (cf 5 2 k).1 ≡ 1 [ZMOD (m:ℤ)] ∧ (cf 5 2 k).2 ≡ 0 [ZMOD (m:ℤ)])
    (hr : run 5 2 x y n = (X,Y)) (hw : 2*(w^2+1)=X) (hz : z^2+9=2*Y) :
    valid m (run 5 2 x y (n%k)) := by
  have hh := period x y m k n hk hp
  rw [hr] at hh
  have red (u : ℤ) : ∃ v : Fin m, (v.val:ℤ) ≡ u [ZMOD (m:ℤ)] := by
    have hm' : 0 < (m:ℤ) := by omega
    have h0 := Int.emod_nonneg u hm'.ne'
    have h1 := Int.emod_lt_of_pos u hm'
    refine ⟨⟨(u%m).toNat,by omega⟩,?_⟩
    simp [Int.ModEq, Int.toNat_of_nonneg h0]
  obtain ⟨i,hi⟩ := red w
  obtain ⟨j,hj⟩ := red z
  refine ⟨⟨i,?_⟩,⟨j,?_⟩⟩
  · apply Int.ModEq.trans ((Int.ModEq.refl 2).mul ((hi.pow 2).add (.refl 1)))
    rw [hw]; exact hh.1
  · apply Int.ModEq.trans ((hj.pow 2).add (.refl 9))
    rw [hz]; exact (Int.ModEq.refl 2).mul hh.2

theorem sieve4 (X Y w z : ℤ) (n : ℕ) (hr : run 5 2 4 5 n=(X,Y))
    (hw : 2*(w^2+1)=X) (hz : z^2+9=2*Y) : 28 ∣ n := by
  have H40 := check 4 5 X Y w z n 40 4 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T40 : ∀ i : Fin 4, valid 40 (run 5 2 4 5 i.val) → i.val = 0 := by
    unfold valid
    decide +kernel
  have R40 := T40 ⟨n%4,by omega⟩ H40
  dsimp only at R40
  have H13 := check 4 5 X Y w z n 13 7 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T13 : ∀ i : Fin 7, valid 13 (run 5 2 4 5 i.val) → i.val = 0 ∨ i.val = 3 ∨ i.val = 4 := by
    unfold valid
    decide +kernel
  have R13 := T13 ⟨n%7,by omega⟩ H13
  dsimp only at R13
  have H83 := check 4 5 X Y w z n 83 7 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T83 : ∀ i : Fin 7, valid 83 (run 5 2 4 5 i.val) → i.val = 0 ∨ i.val = 5 ∨ i.val = 6 := by
    unfold valid
    decide +kernel
  have R83 := T83 ⟨n%7,by omega⟩ H83
  dsimp only at R83
  omega
#print axioms sieve4

theorem sieve10 (X Y w z : ℤ) (n : ℕ) (hr : run 5 2 10 9 n=(X,Y))
    (hw : 2*(w^2+1)=X) (hz : z^2+9=2*Y) : 84 ∣ n := by
  have H40 := check 10 9 X Y w z n 40 4 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T40 : ∀ i : Fin 4, valid 40 (run 5 2 10 9 i.val) → i.val = 0 := by
    unfold valid
    decide +kernel
  have R40 := T40 ⟨n%4,by omega⟩ H40
  dsimp only at R40
  have H13 := check 10 9 X Y w z n 13 7 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T13 : ∀ i : Fin 7, valid 13 (run 5 2 10 9 i.val) → i.val = 0 ∨ i.val = 3 ∨ i.val = 6 := by
    unfold valid
    decide +kernel
  have R13 := T13 ⟨n%7,by omega⟩ H13
  dsimp only at R13
  have H83 := check 10 9 X Y w z n 83 7 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T83 : ∀ i : Fin 7, valid 83 (run 5 2 10 9 i.val) → i.val = 0 ∨ i.val = 1 := by
    unfold valid
    decide +kernel
  have R83 := T83 ⟨n%7,by omega⟩ H83
  dsimp only at R83
  have H11 := check 10 9 X Y w z n 11 3 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T11 : ∀ i : Fin 3, valid 11 (run 5 2 10 9 i.val) → i.val = 0 := by
    unfold valid
    decide +kernel
  have R11 := T11 ⟨n%3,by omega⟩ H11
  dsimp only at R11
  omega
#print axioms sieve10

/- Seed (4,5). Two half powers give simultaneous restrictions modulo 19. -/
def Cycle (p r : ℤ) : Prop :=
  (p%76=49 ∧ r%76=13) ∨ (p%76=13 ∧ r%76=33) ∨ (p%76=33 ∧ r%76=49)

theorem cycle_next (p r : ℤ) (h : Cycle p r) : Cycle (2*p^2-1) (2*r^2-1) := by
  have red (w : ℤ) : (2*w^2-1)%76=(2*(w%76)^2-1)%76 := by
    have hw : w ≡ w%76 [ZMOD 76] := by simp [Int.ModEq]
    exact ((Int.ModEq.refl 2).mul (hw.pow 2)).sub (.refl 1)
  unfold Cycle at *
  rw [red,red r]
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> decide

theorem no19 (p z : ℤ) (hp : 0<p) (hm : p%76=13 ∨ p%76=33)
    (hz : z^2 ≡ -19 [ZMOD p]) : False := by
  have hj : J(-19 | p.toNat) = -1 := by
    rw [jacobiSym.mod_right _ (show Odd p.toNat by rw [Nat.odd_iff]; omega)]
    change J(-19 | p.toNat%76) = -1
    rcases (show p.toNat%76=13 ∨ p.toNat%76=33 by omega) with h|h <;> rw [h] <;> norm_num
  rw [← jacobiSym.mod_left' (show z^2%(p.toNat:ℤ) = -19%(p.toNat:ℤ) by
    rw [Int.toNat_of_nonneg hp.le]; exact hz),jacobiSym.pow_left] at hj
  nlinarith [sq_nonneg (J(z | p.toNat))]

theorem minus_seed (p q Y z : ℤ) (n : ℕ) (hn : Odd n) (hu : p^2-6*q^2=1)
    (hr : (run p q 4 5 (2*n)).2=Y) (hz : z^2+9=2*Y) :
    z^2 ≡ -19 [ZMOD p] := by
  rw [twice _ _ _ _ _ hu] at hr
  have hh (k : ℕ) : (run (2*p^2-1) (2*p*q) 4 5 k).2 ≡ (-1)^k*5 [ZMOD p] := by
    induction k with
    | zero => simp [run,Int.ModEq]
    | succ k ih =>
      rw [run,pow_succ' (-1:ℤ) k]
      dsimp only
      apply Int.ModEq.trans (b := -(run (2*p^2-1) (2*p*q) 4 5 k).2)
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨-4*q*(run (2*p^2-1) (2*p*q) 4 5 k).1-2*p*(run (2*p^2-1) (2*p*q) 4 5 k).2,?_⟩
        ring
      · simpa using ih.neg
  have h := hh n
  rw [hr,hn.neg_one_pow] at h
  rw [show z^2=2*Y-9 by omega,show (-19:ℤ)=2*(-1*5)-9 by decide]
  exact ((Int.ModEq.refl 2).mul h).sub (.refl _)

theorem first (Y z p q r s : ℤ) (k : ℕ) (hk : 0 < k) (hz : z^2+9=2*Y)
    (hp : 0<p) (hr : 0<r) (hu : p^2-6*q^2=1) (hv : r^2-6*s^2=1)
    (hc : Cycle p r) (h1 : (run p q 4 5 (2*(7*k))).2=Y)
    (h2 : (run r s 4 5 (2*k)).2=Y) : False := by
  rcases Nat.even_or_odd k with ⟨j,hj⟩|ho
  · rw [show 2*(7*k)=2*(2*(7*j)) by omega,twice _ _ _ _ _ hu] at h1
    rw [show 2*k=2*(2*j) by omega,twice _ _ _ _ _ hv] at h2
    exact first Y z (2*p^2-1) (2*p*q) (2*r^2-1) (2*r*s) j (by omega) hz
      (by nlinarith) (by nlinarith) (by linear_combination 4*p^2*hu)
      (by linear_combination 4*r^2*hv) (cycle_next p r hc) h1 h2
  · have h := minus_seed p q Y z (7*k) ((show Odd 7 by decide).mul ho) hu h1 hz
    have h' := minus_seed r s Y z k ho hv h2 hz
    unfold Cycle at hc
    by_cases h0 : p%76=49
    · exact no19 r z hr (by omega) h'
    · exact no19 p z hp (by omega) h
termination_by k
decreasing_by omega
#print axioms first

theorem neg_one {a : ℕ} (h : a%4=1) : J(-1 | a) = 1 := by
  rw [jacobiSym.mod_right _ (show Odd a by rw [Nat.odd_iff]; omega)]
  change J(-1 | a%4) = 1
  rw [h,jacobiSym.one_right]

theorem no_residue (a p L m x : ℤ) (ha : 0<a) (hp : 0<p) (hl : 0<L)
    (ha4 : a%4=1) (hp4 : p%4=1) (hl2 : L%2=1)
    (hpa : a = 2*p^2-1) (hlm : L ∣ m*a-251)
    (hj : J(m*251 | L.toNat) = -1)
    (hr : L ≡ p*x^2 [ZMOD a] ∨ L ≡ -(p*x^2) [ZMOD a]) : False := by
  have ha' : (a.toNat:ℤ) = a := by omega
  have hp' : (p.toNat:ℤ) = p := by omega
  have hl' : (L.toNat:ℤ) = L := by omega
  have ha4' : a.toNat%4=1 := by omega
  have hp4' : p.toNat%4=1 := by omega
  have hw : J(p | a.toNat) = 1 := by
    have H := jacobiSym.quadratic_reciprocity_one_mod_four' (show Odd p.toNat by rw [Nat.odd_iff]; omega) ha4'
    rw [hp',ha'] at H
    rw [H, ← neg_one hp4']
    apply jacobiSym.mod_left'
    rw [hp']
    exact Int.modEq_iff_dvd.mpr ⟨-2*p, by rw [hpa]; ring⟩
  have hlw := jacobiSym.quadratic_reciprocity_one_mod_four' (show Odd L.toNat by rw [Nat.odd_iff]; omega) ha4'
  rw [hl',ha'] at hlw
  have hpos : 0 ≤ J(a | L.toNat) := by
    rw [← hlw]
    rcases hr with h | h
    · rw [jacobiSym.mod_left' (show L % (a.toNat:ℤ) = p*x^2 % (a.toNat:ℤ) by rw [ha']; exact h),
        jacobiSym.mul_left,hw,jacobiSym.pow_left,one_mul]
      exact sq_nonneg _
    · rw [jacobiSym.mod_left' (show L % (a.toNat:ℤ) = -(p*x^2) % (a.toNat:ℤ) by rw [ha']; exact h),
        ← neg_one_mul, jacobiSym.mul_left,neg_one ha4',one_mul,
        jacobiSym.mul_left,hw,jacobiSym.pow_left,one_mul]
      exact sq_nonneg _
  have hh : J(251 | L.toNat) = J(m*a | L.toNat) := by
    apply jacobiSym.mod_left'
    rw [hl']
    exact Int.modEq_iff_dvd.mpr hlm
  rw [jacobiSym.mul_left,hh,jacobiSym.mul_left] at hj
  nlinarith only [hj, mul_nonneg (sq_nonneg (J(m | L.toNat))) hpos]

def State (p t : ℤ) : Prop :=
  (p%58985=17444 ∧ t%58985=43905) ∨
  (p%58985=38026 ∧ t%58985=35160) ∨
  (p%58985=36771 ∧ t%58985=21315) ∨
  (p%58985=45556 ∧ t%58985=21355) ∨
  (p%58985=41791 ∧ t%58985=17550) ∨
  (p%58985=1631 ∧ t%58985=25120) ∨
  (p%58985=11671 ∧ t%58985=11275) ∨
  (p%58985=31751 ∧ t%58985=48965) ∨
  (p%58985=26731 ∧ t%58985=40140) ∨
  (p%58985=4141 ∧ t%58985=31395) ∨
  (p%58985=25476 ∧ t%58985=7510) ∨
  (p%58985=29241 ∧ t%58985=13825) ∨
  (p%58985=38026 ∧ t%58985=6255) ∨
  (p%58985=36771 ∧ t%58985=50220) ∨
  (p%58985=45556 ∧ t%58985=51435) ∨
  (p%58985=41791 ∧ t%58985=46455) ∨
  (p%58985=1631 ∧ t%58985=55200) ∨
  (p%58985=11671 ∧ t%58985=40180) ∨
  (p%58985=31751 ∧ t%58985=20060) ∨
  (p%58985=26731 ∧ t%58985=10060) ∨
  (p%58985=4141 ∧ t%58985=2490) ∨
  (p%58985=25476 ∧ t%58985=36415) ∨
  (p%58985=29241 ∧ t%58985=43905)

theorem step_state {p t : ℤ} (hs : State p t) : State (2*p^2-1) (2*p*t) := by
  have hp : p ≡ p%58985 [ZMOD 58985] := by simp [Int.ModEq]
  have ht : t ≡ t%58985 [ZMOD 58985] := by simp [Int.ModEq]
  have h : (2*p^2-1)%58985 = (2*(p%58985)^2-1)%58985 :=
    ((Int.ModEq.refl 2).mul (hp.pow 2)).sub (.refl _)
  have h' : (2*p*t)%58985 = (2*(p%58985)*(t%58985))%58985 :=
    ((Int.ModEq.refl 2).mul hp).mul ht
  unfold State at *
  rw [h,h']
  rcases hs with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> decide +kernel

theorem residue_table {p t L : ℤ} (hs : State p t) (hl : 0<L) (ho : L%2=1)
    (he : L=27*t+p ∨ L=27*t-p) : J(235*251 | L.toNat) = -1 := by
  have hp : p ≡ p%58985 [ZMOD 58985] := by simp [Int.ModEq]
  have ht : t ≡ t%58985 [ZMOD 58985] := by simp [Int.ModEq]
  change J(↑(58985:ℕ) | L.toNat) = -1
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (by decide)
     (show Odd L.toNat by rw [Nat.odd_iff]; omega), Int.toNat_of_nonneg hl.le]
  have H : J(27*(t%58985)+p%58985 | 58985) = -1 ∧
      J(27*(t%58985)-p%58985 | 58985) = -1 := by
    rcases hs with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> norm_num
  rcases he with rfl|rfl
  · rw [jacobiSym.mod_left' (b:=58985) (((Int.ModEq.refl 27).mul ht).add hp)]
    exact H.1
  · rw [jacobiSym.mod_left' (b:=58985) (((Int.ModEq.refl 27).mul ht).sub hp)]
    exact H.2
#print axioms residue_table
theorem odd_step (a b x y : ℤ) (n : ℕ) (hn : a^2-6*b^2=1) :
    ∃ e : ℤ, (e=1 ∨ e= -1) ∧
      (run a b x y (2*n+1)).1 ≡ e*3*b*y [ZMOD a] ∧
      (run a b x y (2*n+1)).2 ≡ e*2*b*x [ZMOD a] := by
  induction n with
  | zero =>
    refine ⟨1,Or.inl rfl,?_,?_⟩
    · simp only [run]
      exact Int.modEq_iff_dvd.mpr ⟨-x, by ring⟩
    · simp only [run]
      exact Int.modEq_iff_dvd.mpr ⟨-y, by ring⟩
  | succ n ih =>
    obtain ⟨e,he,hx,hy⟩ := ih
    let z := run a b x y (2*n+1)
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega, run, run]
    refine ⟨-e,by omega,?_,?_⟩
    · apply Int.ModEq.trans (b := -z.1)
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨-2*a*z.1-6*b*z.2,?_⟩
        dsimp [z]
        linear_combination (run a b x y (2*n+1)).1 * hn
      · simpa [z] using hx.neg
    · apply Int.ModEq.trans (b := -z.2)
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨-2*a*z.2-4*b*z.1,?_⟩
        dsimp [z]
        linear_combination (run a b x y (2*n+1)).2 * hn
      · simpa [z] using hy.neg

theorem second (X w p t : ℤ) (k : ℕ) (hk : 0<k) (hw : 2*(w^2+1)=X)
    (hp : 0<p) (ht : 0<t) (hu : p^2-24*t^2=1) (hs : State p t)
    (hp4 : p%4=1) (ht2 : t%2=0)
    (hr : (run (2*p^2-1) (4*p*t) 10 9 k).1=X) : False := by
  let a := 2*p^2-1
  let b := 4*p*t
  have ha : a=2*p^2-1 := rfl
  have ha' : a=48*t^2+1 := by linarith
  have hap : 0<a := by nlinarith
  have ha4 : a%4=1 := by omega
  have hn : a^2-6*b^2=1 := by unfold a b; linear_combination 4*p^2*hu
  rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
  · rw [show k=2*j by omega, twice _ _ _ _ _ hn] at hr
    apply second X w a (2*p*t) j (by omega) hw hap (by positivity) (by
      unfold a
      linear_combination 4*p^2*hu) (step_state hs) ha4 (by rw [mul_assoc]; omega)
    rw [show 4*a*(2*p*t)=2*a*b by unfold b; ring]
    exact hr
  rw [hj] at hr
  obtain ⟨e,he,hx,_⟩ := odd_step a b 10 9 j hn
  change (run a b 10 9 (2*j+1)).1=X at hr
  rw [hr,← hw] at hx
  let L := 27*t-e*p
  have he2 : e^2=1 := by rcases he with rfl|rfl <;> decide
  have hl : L=27*t+p ∨ L=27*t-p := by unfold L; rcases he with rfl|rfl <;> simp
  have hp27 : p < 27*t := by nlinarith
  have hpos : 0<L := by omega
  have ho : L%2=1 := by omega
  apply no_residue a p L 235 w hap hp hpos ha4 hp4 ho ha
  · refine ⟨16*(27*t+e*p),?_⟩
    unfold L
    linear_combination 235*ha + 486*hu + 16*p^2*he2
  · exact residue_table hs hpos ho hl
  have h : L ≡ e*(p*w^2) [ZMOD a] := by
    obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hx
    have hh : 2*(e*(p*w^2)-L) = a*(54*t-e*p*v) := by
      unfold L
      unfold b at hv
      linear_combination -e*p*hv - 54*t*ha + 108*p^2*t*he2
    apply Int.modEq_iff_dvd.mpr
    refine ⟨p^2*(54*t-e*p*v)-(e*(p*w^2)-L),?_⟩
    linear_combination p^2*hh + (e*(p*w^2)-L)*ha
  rcases he with rfl|rfl
  · left; simpa using h
  · right; simpa using h
termination_by k
decreasing_by omega
#print axioms second

theorem pell_solution (X Y w z : ℤ) (hx : 0<X) (hy : 0<Y) (hn : 3*Y^2-2*X^2=43)
    (hw : 2*(w^2+1)=X) (hz : z^2+9=2*Y) : Seed X Y := by
  obtain ⟨x,y,n,hs,hr⟩ := reduce_pell X Y hx hy hn
  by_cases hn0 : n=0
  · subst n
    simp [run] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact hs
  exfalso
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨k,hk⟩ := sieve4 X Y w z n hr hw hz
    have h1 := congrArg Prod.snd hr
    have h2 := congrArg Prod.snd hr
    rw [show n=2*(2*(7*k)) by omega,stretch] at h1
    rw [show n=14*(2*k) by omega,stretch] at h2
    apply first Y z 49 20 43374646022449 17707625088140 k (by omega) hz
      (by decide) (by decide) (by decide) (by decide) (by unfold Cycle; decide)
    · exact h1
    · rw [show cf 5 2 14 = (43374646022449,17707625088140) by decide +kernel] at h2
      exact h2
  · obtain ⟨k,hk⟩ := sieve10 X Y w z n hr hw hz
    let p : ℤ := 326413281862167585765324417031740390672049
    let t : ℤ := 66628832152464491044351152423517323360210
    have h := congrArg Prod.fst hr
    rw [show n=42*(2*k) by omega,stretch,
      show cf 5 2 42 = (p,2*t) by unfold p t; decide +kernel] at h
    change (run p (2*t) 10 9 (2*k)).1=X at h
    rw [twice _ _ _ _ _ (by unfold p t; decide)] at h
    apply second X w p t k (by omega) hw (by unfold p; decide) (by unfold t; decide)
      (by unfold p t; decide) (by unfold State p t; decide) (by unfold p; decide)
      (by unfold t; decide)
    rw [show 4*p*t=2*p*(2*t) by ring]
    exact h

theorem pair_minus_two (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hp : a+b= -2) : a*b*c*d=0 := by
  have ha : a= -b-2 := by omega
  have hd : d=3-c := by omega
  subst a d
  let X := (b+2)^2+b^2
  let Y := c^2+(3-c)^2
  have hn : 3*Y^2-2*X^2=43 := by
    unfold X Y
    apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
    linear_combination 4*hf
  have hw : 2*((b+1)^2+1)=X := by unfold X; ring
  have hz : (2*c-3)^2+9=2*Y := by unfold Y; ring
  have hx : 0<X := by nlinarith [sq_nonneg (b+1)]
  have hy : 0<Y := by nlinarith [sq_nonneg (2*c-3)]
  rcases pell_solution X Y (b+1) (2*c-3) hx hy hn hw hz with ⟨h,_⟩|⟨_,h⟩
  · have hb : (-b-2)*b=0 := by unfold X at h; linarith
    rw [hb]; ring
  · have hc : c*(3-c)=0 := by unfold Y at h; linarith
    rw [mul_assoc _ c, hc, mul_zero]

theorem exclude_pair (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hne : a*b*c*d ≠ 0) :
    a+b ≠ -2 ∧ a+b ≠ 3 := by
  refine ⟨fun h => hne (pair_minus_two a b c d hs hf h), fun h => hne ?_⟩
  have ht := pair_minus_two c d a b (by omega) (by linarith) (by omega)
  linear_combination ht

#print axioms reduce_pell
#print axioms pell_solution
#print axioms pair_minus_two
#print axioms exclude_pair
end BalancedTwo

