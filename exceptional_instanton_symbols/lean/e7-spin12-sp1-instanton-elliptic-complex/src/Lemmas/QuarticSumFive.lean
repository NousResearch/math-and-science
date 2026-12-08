import Lemmas.QuarticSumAssembly
namespace E7Spin12Sp1InstantonComplex.QuarticSumBits
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
attribute [local irreducible] sectionSum support
theorem five_parts (d : Bool) (a h v₀ v₁ v₂ v₃ v₄ : ℕ)
    (h₀ : sectionSum d a h = v₀) (h₁ : sectionSum d (a+h) h = v₁)
    (h₂ : sectionSum d (a+h+h) h = v₂) (h₃ : sectionSum d (a+h+h+h) h = v₃)
    (h₄ : sectionSum d (a+h+h+h+h) h = v₄) : sectionSum d a (5*h) = v₀+v₁+v₂+v₃+v₄ := by
  rw [show 5*h=h+(h+(h+(h+h))) by omega, split_section d a h,split_section d (a+h) h,split_section d (a+h+h) h,split_section d (a+h+h+h) h,h₀,h₁,h₂,h₃,h₄]; omega
end E7Spin12Sp1InstantonComplex.QuarticSumBits
