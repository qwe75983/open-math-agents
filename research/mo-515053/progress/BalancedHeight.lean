import FiniteSearch
namespace FiniteSearch
set_option maxHeartbeats 32000000
set_option maxRecDepth 16000

theorem checked : grid 157 = true := by decide +kernel

theorem balanced_height (w x y z : ℤ) (hs : w+x+y+z=1)
    (hf : w^5+x^5+y^5+z^5=1) (hne : w*x*y*z ≠ 0) :
    10098039121 < max (max |w| |x|) (max |y| |z|) :=
  height 157 (by decide) checked w x y z hs hf hne

#print axioms checked
#print axioms balanced_height
end FiniteSearch
