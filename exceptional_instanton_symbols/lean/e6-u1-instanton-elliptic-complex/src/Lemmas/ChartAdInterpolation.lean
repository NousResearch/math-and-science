import Lemmas.ChartReconstruction
namespace E6InstantonComplex.ChartAd
variable {A : Type*} [Ring A]
def step (s t x : A) := s*x-x*t
def iter (s t x : A) : ℕ → A | 0 => x | n+1 => step s t (iter s t x n)
def rem5 (s : A) := s^5-5*s^3+4*s
def pp (s : A) := s^4+6*s^3+23*s^2+66*s+96
set_option maxHeartbeats 6000000 in
theorem interpolation (s t x : A) (hs : rem5 s = 0) (ht : rem5 t = 0) : (70:A)*pp s*x*pp (-t) = let u := iter s t x; u 8 + 12*u 7 + 98*u 6 + 840*u 5 + 6209*u 4 + 35868*u 3 + 154972*u 2 + 447120*u 1 + 645120*x := by
  dsimp only
  let rs := rem5 s; let rt := rem5 t
  have h : (70:A)*pp s*x*pp (-t) - (iter s t x 8 + 12*iter s t x 7 + 98*iter s t x 6 + 840*iter s t x 5 + 6209*iter s t x 4 + 35868*iter s t x 3 + 154972*iter s t x 2 + 447120*iter s t x 1 + 645120*x) = -s^3*rs*x + 8*s^2*rs*x*t - 12*s^2*rs*x - 28*s*rs*x*t^2 + 84*s*rs*x*t - 103*s*rs*x + 56*rs*x*t^3 - 252*rs*x*t^2 + 628*rs*x*t - 900*rs*x + 56*s^3*x*rt + 252*s^2*x*rt + 628*s*x*rt - x*t^3*rt + 8*s*x*t^2*rt + 12*x*t^2*rt - 28*s^2*x*t*rt - 84*s*x*t*rt - 103*x*t*rt + 900*x*rt := by
    dsimp [iter,step,rs,rt,rem5,pp]; noncomm_ring
  rw [show rs = 0 from hs, show rt = 0 from ht] at h; apply sub_eq_zero.mp; simpa using h
end E6InstantonComplex.ChartAd
