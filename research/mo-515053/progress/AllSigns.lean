import InfiniteChart
namespace ThreeCurves
open Denominator
set_option maxHeartbeats 2000000

def Rich (a b : ℤ) := b ≠ 0 ∧ a^2 ≠ 4*b ∧ (chart a b).Infinite

def ThreeRich (u v k : ℤ) :=
  Rich (2*u^3*v) (u*v^2*(u^5+k)) ∧
  Rich (2*u*v^3) (u^2*v*(v^5-k)) ∧
  Rich (-2*u^3*v^3) (u*v*(v^5-k)*(u^5+k))

theorem nonsingular (u v k : ℤ) (hu : u%2=1) (hv : v%2=0) (hv0 : v≠0)
    (hk : 5*k=4*(v^5-u^5-4)) (h : Test u v k) : ThreeRich u v k := by
  have h1 := odd5 u
  have h2 := odd5 v
  have hu0 : u≠0 := by omega
  have hk0 : k≠0 := by omega
  have h3 : u^5+k≠0 := by omega
  have h4 : v^5-k≠0 := by
    have h5 : (8:ℤ) ∣ v^5 := by
      have h' : v = 2*(v/2) := by omega
      refine ⟨4*(v/2)^5,?_⟩
      conv => lhs; rw [h']
      ring
    omega
  have h5 : u^5-v^5+k≠0 := by omega
  obtain ⟨a,b,c⟩ := h
  refine ⟨⟨by exact mul_ne_zero (mul_ne_zero hu0 (pow_ne_zero _ hv0)) h3,?_,
    infinite_chart _ _ a⟩,⟨by exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu0) hv0) h4,?_,
    infinite_chart _ _ b⟩,⟨by exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hv0) h4) h3,?_,
    infinite_chart _ _ c⟩⟩
  · rw [← sub_ne_zero,show (2*u^3*v)^2-4*(u*v^2*(u^5+k))= -4*u*v^2*k by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hu0) (pow_ne_zero _ hv0)) hk0
  · rw [← sub_ne_zero,show (2*u*v^3)^2-4*(u^2*v*(v^5-k))=4*u^2*v*k by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hu0)) hv0) hk0
  · rw [← sub_ne_zero,show (-2*u^3*v^3)^2-4*(u*v*(v^5-k)*(u^5+k))=
      4*u*v*k*(u^5-v^5+k) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hu0) hv0) hk0) h5

theorem all_signs : Original ↔ Triple ∨ ∃ u v k, Target u v k ∧ ThreeRich u v k := by
  constructor
  · intro ho
    rcases unrestricted.mp ho with h|⟨u,v,k,ht,hs⟩
    · exact Or.inl h
    exact Or.inr ⟨u,v,k,ht,nonsingular u v k ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 hs⟩
  · rintro (h|⟨u,v,k,ht,_⟩)
    · exact unrestricted.mpr (Or.inl h)
    obtain ⟨x,y,hc⟩ := (target_iff _ _ _).mp ht
    exact recover _ _ _ _ _ hc

theorem blind_family (u v k : ℤ) (hu : u%2=1) (hv : v=u-1) (hn : v≠0)
    (hk : 5*k=4*(v^5-u^5-4)) : ThreeRich u v k :=
  nonsingular u v k hu (by omega) hn hk (blind_spot u v k hu hv hn hk).1

#print axioms all_signs
#print axioms blind_family
end ThreeCurves
