import Lemmas.FourSyzygyReplay
namespace F4Sp3Sp1InstantonComplex.FourSyz
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000

-- The 21 longest overlapping computations in the fourth block each receive a separate kernel check.
private theorem row2160 : test 2160 := by decide +kernel
private theorem row2161 : test 2161 := by decide +kernel
private theorem row2162 : test 2162 := by decide +kernel
private theorem row2163 : test 2163 := by decide +kernel
private theorem row2164 : test 2164 := by decide +kernel
private theorem row2165 : test 2165 := by decide +kernel
private theorem row2166 : test 2166 := by decide +kernel
private theorem row2167 : test 2167 := by decide +kernel
private theorem row2168 : test 2168 := by decide +kernel
private theorem row2169 : test 2169 := by decide +kernel
private theorem row2170 : test 2170 := by decide +kernel
private theorem row2171 : test 2171 := by decide +kernel
private theorem row2172 : test 2172 := by decide +kernel
private theorem row2173 : test 2173 := by decide +kernel
private theorem row2174 : test 2174 := by decide +kernel
private theorem row2175 : test 2175 := by decide +kernel
private theorem row2176 : test 2176 := by decide +kernel
private theorem row2177 : test 2177 := by decide +kernel
private theorem row2178 : test 2178 := by decide +kernel
private theorem row2179 : test 2179 := by decide +kernel
private theorem row2180 : test 2180 := by decide +kernel

private theorem block3 (i : Fin 42) : test (2142+i.val) := by
  fin_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact row2160
  · exact row2161
  · exact row2162
  · exact row2163
  · exact row2164
  · exact row2165
  · exact row2166
  · exact row2167
  · exact row2168
  · exact row2169
  · exact row2170
  · exact row2171
  · exact row2172
  · exact row2173
  · exact row2174
  · exact row2175
  · exact row2176
  · exact row2177
  · exact row2178
  · exact row2179
  · exact row2180
  · decide +kernel
  · decide +kernel
  · decide +kernel

-- Keep each other 42-entry block as an opaque theorem.
private theorem block0 : ∀ i : Fin 42, test (2016+i.val) := by decide +kernel
private theorem block1 : ∀ i : Fin 42, test (2058+i.val) := by decide +kernel
private theorem block2 : ∀ i : Fin 42, test (2100+i.val) := by decide +kernel
private theorem block4 : ∀ i : Fin 42, test (2184+i.val) := by decide +kernel
private theorem block5 : ∀ i : Fin 42, test (2226+i.val) := by decide +kernel
private theorem block6 : ∀ i : Fin 42, test (2268+i.val) := by decide +kernel
private theorem block7 : ∀ i : Fin 42, test (2310+i.val) := by decide +kernel
private theorem block8 : ∀ i : Fin 42, test (2352+i.val) := by decide +kernel
private theorem block9 : ∀ i : Fin 42, test (2394+i.val) := by decide +kernel
private theorem block10 : ∀ i : Fin 42, test (2436+i.val) := by decide +kernel
private theorem block11 : ∀ i : Fin 42, test (2478+i.val) := by decide +kernel
private theorem block12 : ∀ i : Fin 42, test (2520+i.val) := by decide +kernel
private theorem block13 : ∀ i : Fin 42, test (2562+i.val) := by decide +kernel
private theorem block14 : ∀ i : Fin 42, test (2604+i.val) := by decide +kernel
private theorem block15 : ∀ i : Fin 42, test (2646+i.val) := by decide +kernel
private theorem block16 : ∀ i : Fin 42, test (2688+i.val) := by decide +kernel
private theorem block17 : ∀ i : Fin 42, test (2730+i.val) := by decide +kernel
private theorem block18 : ∀ i : Fin 42, test (2772+i.val) := by decide +kernel
private theorem block19 : ∀ i : Fin 42, test (2814+i.val) := by decide +kernel
private theorem block20 : ∀ i : Fin 42, test (2856+i.val) := by decide +kernel
private theorem block21 : ∀ i : Fin 42, test (2898+i.val) := by decide +kernel
private theorem block22 : ∀ i : Fin 42, test (2940+i.val) := by decide +kernel
private theorem block23 : ∀ i : Fin 42, test (2982+i.val) := by decide +kernel

theorem part1 (b : Fin 24) : ∀ i : Fin 42, test (2016+42*b.val+i.val) := by
  fin_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
end F4Sp3Sp1InstantonComplex.FourSyz
