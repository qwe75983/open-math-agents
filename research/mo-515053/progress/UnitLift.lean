import UnitCertificate

namespace ThreeEqual
set_option maxHeartbeats 3000000
variable {R : Type*} [CommRing R]

theorem raise_level (m x y : R) :
    ∃ z : R, (1+11*m*(x+11*y))^11=1+11^2*m*(x+11*z) := by
  let a := x+11*y
  refine ⟨y+5*m*a^2+165*m^2*a^3+3630*m^3*a^4+(462*11^2)*m^4*a^5+
    (462*11^3)*m^5*a^6+(330*11^4)*m^6*a^7+(165*11^5)*m^7*a^8+
    (55*11^6)*m^8*a^9+(11*11^7)*m^9*a^10+11^8*m^10*a^11,?_⟩
  have h : 1+11*m*(x+11*y)=1+11*m*a := rfl
  rw [h]
  have ha : a=x+11*y := rfl
  linear_combination 121*m*ha

theorem lift_all (u x y : R) (hu : u=1+11*(x+11*y)) (n : ℕ) :
    ∃ z : R, u^(11^n)=1+11^(n+1)*(x+11*z) := by
  induction n with
  | zero => exact ⟨y,by simpa using hu⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := raise_level ((11:R)^n) x a
    refine ⟨b,?_⟩
    rw [pow_succ (11:ℕ),pow_mul,ha,pow_succ' (11:R) n,hb]
    ring

theorem solution_lead (a c m t : R) (ht : t^5=3) (he : a^5+3*(11*m*c)^5=1) :
    ∃ z : R, (a+11*m*c*t)^5=1+11*m*(5*a^4*c*t+11*z) := by
  refine ⟨10*a^3*m*c^2*t^2+110*a^2*m^2*c^3*t^3+605*a*m^3*c^4*t^4,?_⟩
  linear_combination he + (11*m*c)^5*ht

#print axioms lift_all
#print axioms solution_lead
end ThreeEqual
