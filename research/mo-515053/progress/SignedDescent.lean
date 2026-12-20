import Mathlib

/-!
# Infinite descent for eight proposed coordinate substitutions
All integers are allowed. Each binary identity is homogeneous of degree five.
This does not decide the original four-variable problem.
-/
namespace DescentTest

def Collision (a b c d u v : ℤ) : Prop :=
  (a*u+b*v)^5 + (c*u+d*v)^5 = u^5+v^5

def Test (p : ℕ) (a b c d : ℤ) : Prop :=
  (a : ZMod p)^5 + (c : ZMod p)^5 ≠ 1 ∧
  ∀ t : ZMod p, ((a : ZMod p)*t + b)^5 + ((c : ZMod p)*t + d)^5 ≠ t^5+1

private theorem both_dvd (p : ℕ) (hp : p.Prime) (a b c d : ℤ) (ht : Test p a b c d)
    (u v : ℤ) (h : Collision a b c d u v) : (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
  let : Fact p.Prime := ⟨hp⟩
  unfold Collision at h
  have he := congrArg (fun z : ℤ => (z : ZMod p)) h
  push_cast at he
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_cases hv : (v : ZMod p) = 0
  · refine ⟨?_,hv⟩
    by_contra hu
    apply ht.1
    apply mul_right_cancel₀ (pow_ne_zero 5 hu)
    rw [hv] at he
    simpa only [mul_zero, add_zero, zero_pow (by decide : 5 ≠ 0), mul_pow, add_mul, one_mul] using he
  · exfalso
    apply ht.2 ((u : ZMod p) / v)
    apply mul_right_cancel₀ (pow_ne_zero 5 hv)
    rw [add_mul, add_mul, one_mul, ← mul_pow, ← mul_pow, ← mul_pow,
        add_mul, add_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hv]
    exact he

theorem descend (p : ℕ) (hp : p.Prime) (a b c d : ℤ) (ht : Test p a b c d)
    (u v : ℤ) (h : Collision a b c d u v) : u = 0 ∧ v = 0 := by
  by_contra hn
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := both_dvd p hp a b c d ht u v h
  have hsmall : Collision a b c d i j := by
    unfold Collision at h ⊢
    apply mul_left_cancel₀ (pow_ne_zero 5 (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero))
    rw [hi,hj] at h
    linear_combination h
  have hij : ¬ (i=0 ∧ j=0) := by
    rintro ⟨rfl,rfl⟩
    simp [hi,hj] at hn
  have hlt : i.natAbs + j.natAbs < u.natAbs + v.natAbs := by
    rw [hi,hj,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,← Nat.mul_add]
    have hpos : 0 < i.natAbs + j.natAbs := by omega
    nlinarith [hp.two_le]
  exact hij (descend p hp a b c d ht i j hsmall)
termination_by u.natAbs + v.natAbs


/-- The eight inverse linear maps, written as rows of a 2 x 2 matrix. -/
def Eight (a b u v : ℤ) : Prop :=
  (a=(16)*u+(-1)*v ∧ b=(15)*u+(1)*v) ∨
  (a=(1)*u+(-2)*v ∧ b=(15)*u+(1)*v) ∨
  (a=(-1)*u+(-4)*v ∧ b=(8)*u+(1)*v) ∨
  (a=(-2)*u+(1)*v ∧ b=(17)*u+(7)*v) ∨
  (a=(-2)*u+(1)*v ∧ b=(3)*u+(14)*v) ∨
  (a=(2)*u+(1)*v ∧ b=(25)*u+(-3)*v) ∨
  (a=(2)*u+(1)*v ∧ b=(7)*u+(-12)*v) ∨
  (a=(2)*u+(1)*v ∧ b=(19)*u+(-6)*v)

/-- All independent sign choices on the smaller coordinates. -/
def SameSum (a b u v : ℤ) : Prop :=
  a^5+b^5=u^5+v^5 ∨ a^5+b^5=u^5+(-v)^5 ∨
  a^5+b^5=(-u)^5+v^5 ∨ a^5+b^5=(-u)^5+(-v)^5

private theorem row1 (u v : ℤ)
    (h : SameSum ((16)*u+(-1)*v) ((15)*u+(1)*v) u v) :
    u=0 ∧ v=0 := by
  rcases h with e|e|e|e
  · have check : Test 23 (16) (-1) (15) (1) := by unfold Test; decide +kernel
    have he : Collision (16) (-1) (15) (1) u v := by
      unfold Collision
      linear_combination e
    exact descend 23 (by decide) _ _ _ _ check _ _ he
  · have check : Test 19 (16) (1) (15) (-1) := by unfold Test; decide +kernel
    have he : Collision (16) (1) (15) (-1) u (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 19 (by decide) _ _ _ _ check _ _ he
  · have check : Test 17 (-16) (-1) (-15) (1) := by unfold Test; decide +kernel
    have he : Collision (-16) (-1) (-15) (1) (-u) v := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 17 (by decide) _ _ _ _ check _ _ he
  · have check : Test 41 (-16) (1) (-15) (-1) := by unfold Test; decide +kernel
    have he : Collision (-16) (1) (-15) (-1) (-u) (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 41 (by decide) _ _ _ _ check _ _ he

private theorem row2 (u v : ℤ)
    (h : SameSum ((1)*u+(-2)*v) ((15)*u+(1)*v) u v) :
    u=0 ∧ v=0 := by
  rcases h with e|e|e|e
  · have check : Test 13 (1) (-2) (15) (1) := by unfold Test; decide +kernel
    have he : Collision (1) (-2) (15) (1) u v := by
      unfold Collision
      linear_combination e
    exact descend 13 (by decide) _ _ _ _ check _ _ he
  · have check : Test 7 (1) (2) (15) (-1) := by unfold Test; decide +kernel
    have he : Collision (1) (2) (15) (-1) u (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 7 (by decide) _ _ _ _ check _ _ he
  · have check : Test 19 (-1) (-2) (-15) (1) := by unfold Test; decide +kernel
    have he : Collision (-1) (-2) (-15) (1) (-u) v := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 19 (by decide) _ _ _ _ check _ _ he
  · have check : Test 7 (-1) (2) (-15) (-1) := by unfold Test; decide +kernel
    have he : Collision (-1) (2) (-15) (-1) (-u) (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 7 (by decide) _ _ _ _ check _ _ he

private theorem row3 (u v : ℤ)
    (h : SameSum ((-1)*u+(-4)*v) ((8)*u+(1)*v) u v) :
    u=0 ∧ v=0 := by
  rcases h with e|e|e|e
  · have check : Test 7 (-1) (-4) (8) (1) := by unfold Test; decide +kernel
    have he : Collision (-1) (-4) (8) (1) u v := by
      unfold Collision
      linear_combination e
    exact descend 7 (by decide) _ _ _ _ check _ _ he
  · have check : Test 13 (-1) (4) (8) (-1) := by unfold Test; decide +kernel
    have he : Collision (-1) (4) (8) (-1) u (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 13 (by decide) _ _ _ _ check _ _ he
  · have check : Test 19 (1) (-4) (-8) (1) := by unfold Test; decide +kernel
    have he : Collision (1) (-4) (-8) (1) (-u) v := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 19 (by decide) _ _ _ _ check _ _ he
  · have check : Test 17 (1) (4) (-8) (-1) := by unfold Test; decide +kernel
    have he : Collision (1) (4) (-8) (-1) (-u) (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 17 (by decide) _ _ _ _ check _ _ he

private theorem row4 (u v : ℤ)
    (h : SameSum ((-2)*u+(1)*v) ((17)*u+(7)*v) u v) :
    u=0 ∧ v=0 := by
  rcases h with e|e|e|e
  · have check : Test 19 (-2) (1) (17) (7) := by unfold Test; decide +kernel
    have he : Collision (-2) (1) (17) (7) u v := by
      unfold Collision
      linear_combination e
    exact descend 19 (by decide) _ _ _ _ check _ _ he
  · have check : Test 17 (-2) (-1) (17) (-7) := by unfold Test; decide +kernel
    have he : Collision (-2) (-1) (17) (-7) u (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 17 (by decide) _ _ _ _ check _ _ he
  · have check : Test 29 (2) (1) (-17) (7) := by unfold Test; decide +kernel
    have he : Collision (2) (1) (-17) (7) (-u) v := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 29 (by decide) _ _ _ _ check _ _ he
  · have check : Test 17 (2) (-1) (-17) (-7) := by unfold Test; decide +kernel
    have he : Collision (2) (-1) (-17) (-7) (-u) (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 17 (by decide) _ _ _ _ check _ _ he

private theorem row5 (u v : ℤ)
    (h : SameSum ((-2)*u+(1)*v) ((3)*u+(14)*v) u v) :
    u=0 ∧ v=0 := by
  rcases h with e|e|e|e
  · have check : Test 17 (-2) (1) (3) (14) := by unfold Test; decide +kernel
    have he : Collision (-2) (1) (3) (14) u v := by
      unfold Collision
      linear_combination e
    exact descend 17 (by decide) _ _ _ _ check _ _ he
  · have check : Test 19 (-2) (-1) (3) (-14) := by unfold Test; decide +kernel
    have he : Collision (-2) (-1) (3) (-14) u (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 19 (by decide) _ _ _ _ check _ _ he
  · have check : Test 47 (2) (1) (-3) (14) := by unfold Test; decide +kernel
    have he : Collision (2) (1) (-3) (14) (-u) v := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 47 (by decide) _ _ _ _ check _ _ he
  · have check : Test 61 (2) (-1) (-3) (-14) := by unfold Test; decide +kernel
    have he : Collision (2) (-1) (-3) (-14) (-u) (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 61 (by decide) _ _ _ _ check _ _ he

private theorem row6 (u v : ℤ)
    (h : SameSum ((2)*u+(1)*v) ((25)*u+(-3)*v) u v) :
    u=0 ∧ v=0 := by
  rcases h with e|e|e|e
  · have check : Test 13 (2) (1) (25) (-3) := by unfold Test; decide +kernel
    have he : Collision (2) (1) (25) (-3) u v := by
      unfold Collision
      linear_combination e
    exact descend 13 (by decide) _ _ _ _ check _ _ he
  · have check : Test 13 (2) (-1) (25) (3) := by unfold Test; decide +kernel
    have he : Collision (2) (-1) (25) (3) u (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 13 (by decide) _ _ _ _ check _ _ he
  · have check : Test 13 (-2) (1) (-25) (-3) := by unfold Test; decide +kernel
    have he : Collision (-2) (1) (-25) (-3) (-u) v := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 13 (by decide) _ _ _ _ check _ _ he
  · have check : Test 23 (-2) (-1) (-25) (3) := by unfold Test; decide +kernel
    have he : Collision (-2) (-1) (-25) (3) (-u) (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 23 (by decide) _ _ _ _ check _ _ he

private theorem row7 (u v : ℤ)
    (h : SameSum ((2)*u+(1)*v) ((7)*u+(-12)*v) u v) :
    u=0 ∧ v=0 := by
  rcases h with e|e|e|e
  · have check : Test 13 (2) (1) (7) (-12) := by unfold Test; decide +kernel
    have he : Collision (2) (1) (7) (-12) u v := by
      unfold Collision
      linear_combination e
    exact descend 13 (by decide) _ _ _ _ check _ _ he
  · have check : Test 13 (2) (-1) (7) (12) := by unfold Test; decide +kernel
    have he : Collision (2) (-1) (7) (12) u (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 13 (by decide) _ _ _ _ check _ _ he
  · have check : Test 7 (-2) (1) (-7) (-12) := by unfold Test; decide +kernel
    have he : Collision (-2) (1) (-7) (-12) (-u) v := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 7 (by decide) _ _ _ _ check _ _ he
  · have check : Test 7 (-2) (-1) (-7) (12) := by unfold Test; decide +kernel
    have he : Collision (-2) (-1) (-7) (12) (-u) (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 7 (by decide) _ _ _ _ check _ _ he

private theorem row8 (u v : ℤ)
    (h : SameSum ((2)*u+(1)*v) ((19)*u+(-6)*v) u v) :
    u=0 ∧ v=0 := by
  rcases h with e|e|e|e
  · have check : Test 43 (2) (1) (19) (-6) := by unfold Test; decide +kernel
    have he : Collision (2) (1) (19) (-6) u v := by
      unfold Collision
      linear_combination e
    exact descend 43 (by decide) _ _ _ _ check _ _ he
  · have check : Test 17 (2) (-1) (19) (6) := by unfold Test; decide +kernel
    have he : Collision (2) (-1) (19) (6) u (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 17 (by decide) _ _ _ _ check _ _ he
  · have check : Test 17 (-2) (1) (-19) (-6) := by unfold Test; decide +kernel
    have he : Collision (-2) (1) (-19) (-6) (-u) v := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 17 (by decide) _ _ _ _ check _ _ he
  · have check : Test 19 (-2) (-1) (-19) (6) := by unfold Test; decide +kernel
    have he : Collision (-2) (-1) (-19) (6) (-u) (-v) := by
      unfold Collision
      linear_combination e
    simpa only [neg_eq_zero] using descend 19 (by decide) _ _ _ _ check _ _ he

/-- No nonzero pair has the same sum of fifth powers after any listed substitution,
even after arbitrary changes of signs and swapping the two new terms. -/
theorem signed_obstruction (a b u v : ℤ) (hm : Eight a b u v)
    (hs : SameSum a b u v) : a=0 ∧ b=0 ∧ u=0 ∧ v=0 := by
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := row1 u v hs
    norm_num
  · obtain ⟨rfl,rfl⟩ := row2 u v hs
    norm_num
  · obtain ⟨rfl,rfl⟩ := row3 u v hs
    norm_num
  · obtain ⟨rfl,rfl⟩ := row4 u v hs
    norm_num
  · obtain ⟨rfl,rfl⟩ := row5 u v hs
    norm_num
  · obtain ⟨rfl,rfl⟩ := row6 u v hs
    norm_num
  · obtain ⟨rfl,rfl⟩ := row7 u v hs
    norm_num
  · obtain ⟨rfl,rfl⟩ := row8 u v hs
    norm_num

end DescentTest
#print axioms DescentTest.signed_obstruction
