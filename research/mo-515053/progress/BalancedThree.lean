import Mathlib
/-!
The balanced fifth-power equation with pair sums -3 and 4.
The Pell form is 4Y² - 3X² = 157. No bound on the coordinates.
-/
open scoped NumberTheorySymbols
namespace BalancedThree
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def run (a b x y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (x,y)
  | n+1 =>
    let z := run a b x y n
    (a*z.1+4*b*z.2, 3*b*z.1+a*z.2)

def Seed (x y : ℤ) : Prop := (x=9 ∧ y=10) ∨ (x=17 ∧ y=16)

theorem reduce_pell (X Y : ℤ) (hx : 0<X) (hy : 0<Y) (hn : 4*Y^2-3*X^2=157) :
    ∃ x y : ℤ, ∃ n : ℕ, Seed x y ∧ run 7 2 x y n = (X,Y) := by
  by_cases h : Y ≤ 43
  · have hb : X ≤ 49 := by nlinarith
    have hs : Seed X Y := by
      unfold Seed
      revert hn
      have hu : ∀ x y : Fin 50, 4*(y.val:ℤ)^2-3*(x.val:ℤ)^2=157 →
          (x.val=9 ∧ y.val=10) ∨ (x.val=17 ∧ y.val=16) := by decide +kernel
      have hh := hu ⟨X.toNat,by omega⟩ ⟨Y.toNat,by omega⟩
      dsimp only at hh
      rw [Int.toNat_of_nonneg hx.le,Int.toNat_of_nonneg hy.le] at hh
      omega
    exact ⟨X,Y,0,hs,rfl⟩
  have hu : 0 < 7*X-8*Y := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ 8*Y-7*X by omega) (show 0 ≤ 8*Y+7*X by omega)]
  have hv : 0 < 7*Y-6*X := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ 6*X-7*Y by omega) (show 0 ≤ 6*X+7*Y by omega)]
  have hv' : 7*Y-6*X < Y := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ Y-X by omega) (show 0 ≤ Y+X by omega)]
  obtain ⟨x,y,n,hs,hr⟩ := reduce_pell (7*X-8*Y) (7*Y-6*X) hu hv (by linear_combination hn)
  refine ⟨x,y,n+1,hs,?_⟩
  rw [run,hr]
  dsimp
  congr 1 <;> ring
termination_by Y.toNat
decreasing_by omega

theorem twice (a b x y : ℤ) (n : ℕ) (hn : a^2-12*b^2=1) :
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
    (a*z.1+12*b*z.2,b*z.1+a*z.2)

theorem shift (a b x y : ℤ) (n k : ℕ) :
    run a b x y (n+k) =
    ((cf a b k).1*(run a b x y n).1 + 4*(cf a b k).2*(run a b x y n).2,
     3*(cf a b k).2*(run a b x y n).1 + (cf a b k).1*(run a b x y n).2) := by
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
    (h : (cf 7 2 k).1 ≡ 1 [ZMOD m] ∧ (cf 7 2 k).2 ≡ 0 [ZMOD m]) :
    (run 7 2 x y n).1 ≡ (run 7 2 x y (n%k)).1 [ZMOD m] ∧
    (run 7 2 x y n).2 ≡ (run 7 2 x y (n%k)).2 [ZMOD m] := by
  by_cases hn : n < k
  · rw [Nat.mod_eq_of_lt hn]; exact ⟨.refl _,.refl _⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
  rw [Nat.add_comm k j,shift,Nat.add_mod_right]
  obtain ⟨h1,h2⟩ := period x y m k j hk h
  constructor
  · simpa using (h.1.mul h1).add (((Int.ModEq.refl 4).mul h.2).mul h2)
  · simpa using (((Int.ModEq.refl 3).mul h.2).mul h1).add (h.1.mul h2)
termination_by n
decreasing_by omega

def valid (m : ℕ) (r : ℤ × ℤ) : Prop :=
  (∃ z : Fin m, ((z.val:ℤ)^2+9) % m = (2*r.1) % m) ∧
  (∃ z : Fin m, (2*((z.val:ℤ)^2+4)) % m = r.2 % m)

theorem check (x y X Y w z : ℤ) (n m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hp : (cf 7 2 k).1 ≡ 1 [ZMOD (m:ℤ)] ∧ (cf 7 2 k).2 ≡ 0 [ZMOD (m:ℤ)])
    (hr : run 7 2 x y n = (X,Y)) (hw : w^2+9=2*X) (hz : 2*(z^2+4)=Y) :
    valid m (run 7 2 x y (n%k)) := by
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
  · apply Int.ModEq.trans ((hi.pow 2).add (.refl 9))
    rw [hw]; exact (Int.ModEq.refl 2).mul hh.1
  · apply Int.ModEq.trans ((Int.ModEq.refl 2).mul ((hj.pow 2).add (.refl 4)))
    rw [hz]; exact hh.2

theorem sieve9 (X Y w z : ℤ) (n : ℕ) (hr : run 7 2 9 10 n=(X,Y))
    (hw : w^2+9=2*X) (hz : 2*(z^2+4)=Y) : 240 ∣ n := by
  have H40 := check 9 10 X Y w z n 40 12 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T40 : ∀ i : Fin 12, valid 40 (run 7 2 9 10 i.val) → i.val = 0 := by
    unfold valid
    decide +kernel
  have R40 := T40 ⟨n%12,by omega⟩ H40
  dsimp only at R40
  have H16 := check 9 10 X Y w z n 16 8 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T16 : ∀ i : Fin 8, valid 16 (run 7 2 9 10 i.val) → i.val = 0 := by
    unfold valid
    decide +kernel
  have R16 := T16 ⟨n%8,by omega⟩ H16
  dsimp only at R16
  have H29 := check 9 10 X Y w z n 29 15 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T29 : ∀ i : Fin 15, valid 29 (run 7 2 9 10 i.val) → i.val = 0 ∨ i.val = 1 ∨ i.val = 4 ∨ i.val = 8 := by
    unfold valid
    decide +kernel
  have R29 := T29 ⟨n%15,by omega⟩ H29
  dsimp only at R29
  have H31 := check 9 10 X Y w z n 31 16 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T31 : ∀ i : Fin 16, valid 31 (run 7 2 9 10 i.val) → i.val = 0 ∨ i.val = 3 ∨ i.val = 7 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 15 := by
    unfold valid
    decide +kernel
  have R31 := T31 ⟨n%16,by omega⟩ H31
  dsimp only at R31
  omega
#print axioms sieve9

theorem sieve17 (X Y w z : ℤ) (n : ℕ) (hr : run 7 2 17 16 n=(X,Y))
    (hw : w^2+9=2*X) (hz : 2*(z^2+4)=Y) : 12 ∣ n := by
  have H40 := check 17 16 X Y w z n 40 12 (by decide) (by decide) (by unfold Int.ModEq; decide +kernel) hr hw hz
  have T40 : ∀ i : Fin 12, valid 40 (run 7 2 17 16 i.val) → i.val = 0 := by
    unfold valid
    decide +kernel
  have R40 := T40 ⟨n%12,by omega⟩ H40
  dsimp only at R40
  omega
#print axioms sieve17

def Cycle (p r : ℤ) : Prop :=
  (p%172=97 ∧ r%172=45) ∨ (p%172=69 ∧ r%172=93) ∨ (p%172=61 ∧ r%172=97) ∨ (p%172=45 ∧ r%172=69) ∨ (p%172=93 ∧ r%172=61)

theorem cycle_next (p r : ℤ) (h : Cycle p r) : Cycle (2*p^2-1) (2*r^2-1) := by
  have red (w : ℤ) : (2*w^2-1)%172=(2*(w%172)^2-1)%172 := by
    have hw : w ≡ w%172 [ZMOD 172] := by simp [Int.ModEq]
    exact ((Int.ModEq.refl 2).mul (hw.pow 2)).sub (.refl 1)
  unfold Cycle at *
  rw [red,red r]
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> decide

theorem no43 (p z : ℤ) (hp : 0<p) (hm : p%172=45 ∨ p%172=61 ∨ p%172=69 ∨ p%172=93)
    (hz : z^2 ≡ -43 [ZMOD p]) : False := by
  have hj : J(-43 | p.toNat) = -1 := by
    rw [jacobiSym.mod_right _ (show Odd p.toNat by rw [Nat.odd_iff]; omega)]
    change J(-43 | p.toNat%172) = -1
    rcases (show p.toNat%172=45 ∨ p.toNat%172=61 ∨ p.toNat%172=69 ∨ p.toNat%172=93 by omega) with h|h|h|h <;> rw [h] <;> norm_num
  rw [← jacobiSym.mod_left' (show z^2%(p.toNat:ℤ) = -43%(p.toNat:ℤ) by
    rw [Int.toNat_of_nonneg hp.le]; exact hz),jacobiSym.pow_left] at hj
  nlinarith [sq_nonneg (J(z | p.toNat))]

theorem minus_seed (p q X z : ℤ) (n : ℕ) (hn : Odd n) (hu : p^2-12*q^2=1)
    (hr : (run p q 17 16 (2*n)).1=X) (hz : z^2+9=2*X) :
    z^2 ≡ -43 [ZMOD p] := by
  rw [twice _ _ _ _ _ hu] at hr
  have hh (k : ℕ) : (run (2*p^2-1) (2*p*q) 17 16 k).1 ≡ (-1)^k*17 [ZMOD p] := by
    induction k with
    | zero => simp [run,Int.ModEq]
    | succ k ih =>
      rw [run,pow_succ' (-1:ℤ) k]
      dsimp only
      apply Int.ModEq.trans (b := -(run (2*p^2-1) (2*p*q) 17 16 k).1)
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨-8*q*(run (2*p^2-1) (2*p*q) 17 16 k).2-2*p*(run (2*p^2-1) (2*p*q) 17 16 k).1,?_⟩
        ring
      · simpa using ih.neg
  have h := hh n
  rw [hr,hn.neg_one_pow] at h
  rw [show z^2=2*X-9 by omega,show (-43:ℤ)=2*(-1*17)-9 by decide]
  exact ((Int.ModEq.refl 2).mul h).sub (.refl _)

theorem first (X z p q r s : ℤ) (k : ℕ) (hk : 0 < k) (hz : z^2+9=2*X)
    (hp : 0<p) (hr : 0<r) (hu : p^2-12*q^2=1) (hv : r^2-12*s^2=1)
    (hc : Cycle p r) (h1 : (run p q 17 16 (2*(3*k))).1=X)
    (h2 : (run r s 17 16 (2*k)).1=X) : False := by
  rcases Nat.even_or_odd k with ⟨j,hj⟩|ho
  · rw [show 2*(3*k)=2*(2*(3*j)) by omega,twice _ _ _ _ _ hu] at h1
    rw [show 2*k=2*(2*j) by omega,twice _ _ _ _ _ hv] at h2
    exact first X z (2*p^2-1) (2*p*q) (2*r^2-1) (2*r*s) j (by omega) hz
      (by nlinarith) (by nlinarith) (by linear_combination 4*p^2*hu)
      (by linear_combination 4*r^2*hv) (cycle_next p r hc) h1 h2
  · have h := minus_seed p q X z (3*k) ((show Odd 3 by decide).mul ho) hu h1 hz
    have h' := minus_seed r s X z k ho hv h2 hz
    unfold Cycle at hc
    by_cases h0 : p%172=97
    · exact no43 r z hr (by omega) h'
    · exact no43 p z hp (by omega) h
termination_by k
decreasing_by omega
#print axioms first

theorem neg_one {a : ℕ} (h : a%4=1) : J(-1 | a) = 1 := by
  rw [jacobiSym.mod_right _ (show Odd a by rw [Nat.odd_iff]; omega)]
  change J(-1 | a%4) = 1
  rw [h,jacobiSym.one_right]

theorem no_residue (a p L m x : ℤ) (ha : 0<a) (hp : 0<p) (hl : 0<L)
    (ha4 : a%4=1) (hp4 : p%4=1) (hl2 : L%2=1)
    (hpa : a = 2*p^2-1) (hlm : L ∣ m*a-(-499))
    (hj : J(m*(-499) | L.toNat) = -1)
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
  have hh : J((-499) | L.toNat) = J(m*a | L.toNat) := by
    apply jacobiSym.mod_left'
    rw [hl']
    exact Int.modEq_iff_dvd.mpr hlm
  rw [jacobiSym.mul_left,hh,jacobiSym.mul_left] at hj
  nlinarith only [hj, mul_nonneg (sq_nonneg (J(m | L.toNat))) hpos]

def State (p t r s : ℤ) : Prop :=
  (p%25948=22093 ∧ t%25948=18294 ∧ r%25948=17577 ∧ s%25948=20358) ∨
  (p%25948=11589 ∧ t%25948=6588 ∧ r%25948=2133 ∧ s%25948=19292) ∨
  (p%25948=22093 ∧ t%25948=18632 ∧ r%25948=17577 ∧ s%25948=18564) ∨
  (p%25948=11589 ∧ t%25948=21356 ∧ r%25948=2133 ∧ s%25948=6656) ∨
  (p%25948=22093 ∧ t%25948=5320 ∧ r%25948=17577 ∧ s%25948=7384)

theorem step_state {p t r s : ℤ} (hs : State p t r s) :
    State (2*p^2-1) (2*p*t) (2*r^2-1) (2*r*s) := by
  have red (u : ℤ) : u ≡ u%25948 [ZMOD 25948] := by simp [Int.ModEq]
  have h (u : ℤ) : (2*u^2-1)%25948 = (2*(u%25948)^2-1)%25948 :=
    ((Int.ModEq.refl 2).mul ((red u).pow 2)).sub (.refl _)
  have h' (u v : ℤ) : (2*u*v)%25948 = (2*(u%25948)*(v%25948))%25948 :=
    ((Int.ModEq.refl 2).mul (red u)).mul (red v)
  unfold State at *
  rw [h p,h' p t,h r,h' r s]
  rcases hs with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩ <;>
    rw [h1,h2,h3,h4] <;> decide +kernel

def Bad (p t : ℤ) : Prop :=
  (p%25948=11589 ∧ (t%25948=6588 ∨ t%25948=21356)) ∨
  (p%25948=17577 ∧ (t%25948=20358 ∨ t%25948=18564 ∨ t%25948=7384))

theorem residue_table {p t L : ℤ} (hs : Bad p t) (hl : 0<L) (ho : L%2=1)
    (he : L=p+27*t ∨ L=p-27*t) : J(13*(-499) | L.toNat) = -1 := by
  rw [jacobiSym.mod_right _ (show Odd L.toNat by rw [Nat.odd_iff]; omega)]
  change J(-6487 | L.toNat%25948) = -1
  have hh : L.toNat%25948=22335 ∨
      L.toNat%25948=12819 ∨
      L.toNat%25948=7829 ∨
      L.toNat%25948=15349 ∨
      L.toNat%25948=25793 ∨
      L.toNat%25948=9361 ∨
      L.toNat%25948=17345 ∨
      L.toNat%25948=5833 ∨
      L.toNat%25948=9361 ∨
      L.toNat%25948=25793 := by
    unfold Bad at hs
    rcases hs with ⟨h,h'|h'⟩|⟨h,h'|h'|h'⟩ <;> rcases he with rfl|rfl <;> omega
  rcases hh with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num
#print axioms residue_table
theorem odd_step (a b x y : ℤ) (n : ℕ) (hn : a^2-12*b^2=1) :
    ∃ e : ℤ, (e=1 ∨ e= -1) ∧
      (run a b x y (2*n+1)).1 ≡ e*4*b*y [ZMOD a] ∧
      (run a b x y (2*n+1)).2 ≡ e*3*b*x [ZMOD a] := by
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
        refine ⟨-2*a*z.1-8*b*z.2,?_⟩
        dsimp [z]
        linear_combination (run a b x y (2*n+1)).1 * hn
      · simpa [z] using hx.neg
    · apply Int.ModEq.trans (b := -z.2)
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨-2*a*z.2-6*b*z.1,?_⟩
        dsimp [z]
        linear_combination (run a b x y (2*n+1)).2 * hn
      · simpa [z] using hy.neg


theorem block (p t Y z : ℤ) (k : ℕ) (hk : Odd k) (hz : 2*(z^2+4)=Y)
    (hp : 0<p) (ht : 0<t) (hu : p^2-768*t^2=1) (hs : Bad p t)
    (hr : (run (2*p^2-1) (16*p*t) 9 10 k).2=Y) : False := by
  let a := 2*p^2-1
  let b := 16*p*t
  have ha : a=2*p^2-1 := rfl
  have ha' : a=1536*t^2+1 := by linarith
  have hap : 0<a := by nlinarith
  have ha4 : a%4=1 := by omega
  have hp4 : p%4=1 := by unfold Bad at hs; omega
  have ht2 : t%2=0 := by unfold Bad at hs; omega
  have hn : a^2-12*b^2=1 := by unfold a b; linear_combination 4*p^2*hu
  obtain ⟨j,hj⟩ := hk
  rw [hj] at hr
  obtain ⟨e,he,_,hx⟩ := odd_step a b 9 10 j hn
  change (run a b 9 10 (2*j+1)).2=Y at hr
  rw [hr,← hz] at hx
  let L := p-e*27*t
  have he2 : e^2=1 := by rcases he with rfl|rfl <;> decide
  have hl : L=p+27*t ∨ L=p-27*t := by unfold L; rcases he with rfl|rfl <;> simp
  have hp27 : 27*t < p := by nlinarith
  have hpos : 0<L := by omega
  have ho : L%2=1 := by omega
  apply no_residue a p L 13 (p^2*z) hap hp hpos ha4 hp4 ho ha
  · refine ⟨512*(p+e*27*t),?_⟩
    unfold L
    linear_combination 13*ha - 486*hu + 373248*t^2*he2
  · exact residue_table hs hpos ho hl
  have h : L ≡ -(p*(p^2*z)^2) [ZMOD a] := by
    obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hx
    have hh : 2*(p*z^2+4*L) = a*(216*e*t-p*v) := by
      unfold L
      unfold b at hv
      linear_combination -p*hv - 216*e*t*ha
    let W := p^2*(216*e*t-p*v)-(p*z^2+4*L)
    have h0 : p*z^2+4*L=a*W := by
      unfold W
      linear_combination p^2*hh + (p*z^2+4*L)*ha
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-p^4*W+(2*p^2+1)*L,?_⟩
    linear_combination -p^4*h0 - (2*p^2+1)*L*ha
  exact Or.inr h

theorem second (Y z p t r s : ℤ) (k : ℕ) (hk : 0<k) (hz : 2*(z^2+4)=Y)
    (hp : 0<p) (ht : 0<t) (hr : 0<r) (hs : 0<s)
    (hu : p^2-768*t^2=1) (hv : r^2-768*s^2=1) (hc : State p t r s)
    (h1 : (run (2*p^2-1) (16*p*t) 9 10 (3*k)).2=Y)
    (h2 : (run (2*r^2-1) (16*r*s) 9 10 k).2=Y) : False := by
  rcases Nat.even_or_odd k with ⟨j,hj⟩|ho
  · rw [show 3*k=2*(3*j) by omega, twice _ _ _ _ _ (by linear_combination 4*p^2*hu)] at h1
    rw [show k=2*j by omega, twice _ _ _ _ _ (by linear_combination 4*r^2*hv)] at h2
    apply second Y z (2*p^2-1) (2*p*t) (2*r^2-1) (2*r*s) j (by omega) hz
      (by nlinarith) (by positivity) (by nlinarith) (by positivity)
      (by linear_combination 4*p^2*hu) (by linear_combination 4*r^2*hv) (step_state hc)
    · rw [show 16*(2*p^2-1)*(2*p*t)=2*(2*p^2-1)*(16*p*t) by ring]
      exact h1
    · rw [show 16*(2*r^2-1)*(2*r*s)=2*(2*r^2-1)*(16*r*s) by ring]
      exact h2
  have hb : Bad p t ∨ Bad r s := by unfold Bad; unfold State at hc; omega
  rcases hb with h|h
  · exact block p t Y z (3*k) ((show Odd 3 by decide).mul ho) hz hp ht hu h h1
  · exact block r s Y z k ho hz hr hs hv h h2
termination_by k
decreasing_by omega
#print axioms second

theorem pell_solution (X Y w z : ℤ) (hx : 0<X) (hy : 0<Y) (hn : 4*Y^2-3*X^2=157)
    (hw : w^2+9=2*X) (hz : 2*(z^2+4)=Y) : Seed X Y := by
  obtain ⟨x,y,n,hs,hr⟩ := reduce_pell X Y hx hy hn
  by_cases hn0 : n=0
  · subst n
    simp [run] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact hs
  exfalso
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨k,hk⟩ := sieve9 X Y w z n hr hw hz
    let p : ℤ := 2849533762217005969423814659495539159748916737
    let t : ℤ := 102823692792557215686029743715149239651971974
    let r : ℤ := 92551063237202497066118482637211077846162633854670960300521881294111050552526139721273902145804215741552051159588708852747799809076160001
    let s : ℤ := 3339648829611558663192769652919832450191130305690652995993130199954297231204777351875713199949178372672522907559587499288870327949474450
    have h1 := congrArg Prod.snd hr
    have h2 := congrArg Prod.snd hr
    rw [show n=40*(2*(3*k)) by omega,stretch,
      show cf 7 2 40 = (p,8*t) by unfold p t; decide +kernel] at h1
    rw [show n=120*(2*k) by omega,stretch,
      show cf 7 2 120 = (r,8*s) by unfold r s; decide +kernel] at h2
    change (run p (8*t) 9 10 (2*(3*k))).2=Y at h1
    change (run r (8*s) 9 10 (2*k)).2=Y at h2
    rw [twice _ _ _ _ _ (by unfold p t; decide)] at h1
    rw [twice _ _ _ _ _ (by unfold r s; decide)] at h2
    apply second Y z p t r s k (by omega) hz (by unfold p; decide) (by unfold t; decide)
      (by unfold r; decide) (by unfold s; decide) (by unfold p t; decide)
      (by unfold r s; decide) (by unfold State p t r s; decide)
    · rw [show 16*p*t=2*p*(8*t) by ring]
      exact h1
    · rw [show 16*r*s=2*r*(8*s) by ring]
      exact h2
  · obtain ⟨k,hk⟩ := sieve17 X Y w z n hr hw hz
    have h1 := congrArg Prod.fst hr
    have h2 := congrArg Prod.fst hr
    rw [show n=2*(2*(3*k)) by omega,stretch] at h1
    rw [show n=6*(2*k) by omega,stretch] at h2
    apply first X w 97 28 3650401 1053780 k (by omega) hw
      (by decide) (by decide) (by decide) (by decide) (by unfold Cycle; decide)
    · exact h1
    · rw [show cf 7 2 6 = (3650401,1053780) by decide +kernel] at h2
      exact h2

theorem pair_minus_three (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hp : a+b= -3) : a*b*c*d=0 := by
  have ha : a= -b-3 := by omega
  have hd : d=4-c := by omega
  subst a d
  let X := (b+3)^2+b^2
  let Y := c^2+(4-c)^2
  have hn : 4*Y^2-3*X^2=157 := by
    unfold X Y
    apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
    linear_combination 4*hf
  have hw : (2*b+3)^2+9=2*X := by unfold X; ring
  have hz : 2*((c-2)^2+4)=Y := by unfold Y; ring
  have hx : 0<X := by nlinarith [sq_nonneg (2*b+3)]
  have hy : 0<Y := by nlinarith [sq_nonneg (c-2)]
  rcases pell_solution X Y (2*b+3) (c-2) hx hy hn hw hz with ⟨h,_⟩|⟨_,h⟩
  · have hb : (-b-3)*b=0 := by unfold X at h; linarith
    rw [hb]; ring
  · have hc : c*(4-c)=0 := by unfold Y at h; linarith
    rw [mul_assoc _ c, hc, mul_zero]

theorem exclude_pair (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hne : a*b*c*d ≠ 0) :
    a+b ≠ -3 ∧ a+b ≠ 4 := by
  refine ⟨fun h => hne (pair_minus_three a b c d hs hf h), fun h => hne ?_⟩
  have ht := pair_minus_three c d a b (by omega) (by linarith) (by omega)
  linear_combination ht

#print axioms reduce_pell
#print axioms pell_solution
#print axioms pair_minus_three
#print axioms exclude_pair
end BalancedThree

