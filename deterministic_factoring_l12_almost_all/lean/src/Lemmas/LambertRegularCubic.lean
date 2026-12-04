import Lemmas.LambertCubicTransfer
import Lemmas.LambertComplexCubic
open PowerSeries

theorem V7.lambertRegularCubic (p : ℕ) [Fact p.Prime] (hp : 3 < p) (A B : PowerSeries (ZMod p)) (hA : ∀ n, coeff n A = if n=0 then -1/48 else -5*(↑(∑ d ∈ n.divisors, d^3 : ℕ) : ZMod p)) (hB : ∀ n, coeff n B = if n=0 then 1/864 else -7*(↑(∑ d ∈ n.divisors, d^5 : ℕ) : ZMod p)/12) (T : PowerSeries (PowerSeries (ZMod p))) (hT : ∀ m n, coeff n (coeff m T) = coeff m (if n=0 then 1+X+C (1/12 : ZMod p)*X^2 else X^2*∑ d ∈ n.divisors, C (d : ZMod p)*((1+X)^d + ((1+X : PowerSeries (ZMod p)).invOfUnit 1)^d-2))) : ((1+X)*(X*derivative T-2*T))^2 = 4*(T^3+C A*X^4*T+C B*X^6) :=
  V7.lambertCubicTransfer V7.lambertComplexCubic p hp A B hA hB T hT
