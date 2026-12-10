import Lemmas.FastCheck

namespace PdcPrimal

def qcla_adder_10_opt : List Nat := [
  69659001033, 69659001034, 69659001035, 69659001036, 69659001037, 69659001038, 69659001039, 69659001040,
  939524312, 939524320, 69659001064, 69659001072, 939524344, 939524672, 939524736, 144115189015380928,
  144115463893289728, 939527680, 939527872, 144115189015384000, 144115189015384832, 144115463893293824, 144115189015387904, 2415919104,
  2684354560, 1152921508633378816, 1152939108604051456, 15032385536, 15837691904, 1152921521518280704, 1152921525007941632, 1152939125783920640,
  1152921537892843520, 144115601332242176, 144115601332246272, 1152947900402106368, 1152947917581975552, 35185311612992, 35185311613056, 144150648265377536,
  144150648265381632, 144150785704331008, 144150785704335104, 72127963722153984, 72128513477967872, 72568572739584, 72130162745409536, 73118462771200,
  72130712501223424, 215505117904896, 215505151459328, 211107138502656, 215505258414080, 576676257580711936, 576676257582809088, 576676257584906240,
  576676257587003392, 215505291968512, 576676257597489152, 576676257603780608, 211107272720384, 213306061094912, 213306195312640, 281475782017024,
  281475916234752, 351844526194688, 352394416226304, 633319637147648, 633869392936960, 914794613858304, 915344369647616, 1125900175278080,
  1125900443713536, 1154065004215926784, 1154065021395795968, 1154073800308948992, 1154073817488818176, 578928057379717120, 578928057381814272, 4503600566894656,
  4503600566894720, 4538784938983488, 4538784938983552, 9640518891864064, 9640518891888640, 298152370020327424, 9921993868640256, 9921993868648448,
  9921993868656640, 9921993868664832, 298153469532094464, 298153469532225536, 9921993868976128, 9921993868984320, 298152370020720640, 298152370021384192,
  298153469533143040, 298153469533274112, 298152370021777408, 594690656075513856, 594690656077611008, 596942455889199104, 596942455891296256, 36028797287399424,
  36028797555834880, 37154697194242048, 37154697462677504
]

private def qcla_adder_10_pow2 : Array Nat := #[
  1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288,
  1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824,
  2147483648, 4294967296, 8589934592, 17179869184, 34359738368, 68719476736, 137438953472, 274877906944, 549755813888,
  1099511627776, 2199023255552, 4398046511104, 8796093022208, 17592186044416, 35184372088832, 70368744177664,
  140737488355328, 281474976710656, 562949953421312, 1125899906842624, 2251799813685248, 4503599627370496,
  9007199254740992, 18014398509481984, 36028797018963968, 72057594037927936, 144115188075855872, 288230376151711744,
  576460752303423488, 1152921504606846976
]

private lemma qcla_adder_10_pow2_eq : ∀ i : Nat, i < 61 → qcla_adder_10_pow2.getD i 0 = 2 ^ i := by
  have h : (List.range 61).all (fun i => qcla_adder_10_pow2.getD i 0 == 2 ^ i) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h

private def qcla_adder_10_pairs : List (Nat × Nat) := mkPairs 61 (qcla_adder_10_opt ++ qcla_adder_10_target)

private lemma qcla_adder_10_b_0  : checkBand512 qcla_adder_10_pairs qcla_adder_10_pow2 61 0  6 = true := by decide +kernel
private lemma qcla_adder_10_b_6  : checkBand512 qcla_adder_10_pairs qcla_adder_10_pow2 61 6  6 = true := by decide +kernel
private lemma qcla_adder_10_b_12 : checkBand512 qcla_adder_10_pairs qcla_adder_10_pow2 61 12 6 = true := by decide +kernel
private lemma qcla_adder_10_b_18 : checkBand512 qcla_adder_10_pairs qcla_adder_10_pow2 61 18 6 = true := by decide +kernel
private lemma qcla_adder_10_b_24 : checkBand512 qcla_adder_10_pairs qcla_adder_10_pow2 61 24 6 = true := by decide +kernel
private lemma qcla_adder_10_b_30 : checkBand512 qcla_adder_10_pairs qcla_adder_10_pow2 61 30 6 = true := by decide +kernel
private lemma qcla_adder_10_b_36 : checkBand512 qcla_adder_10_pairs qcla_adder_10_pow2 61 36 6 = true := by decide +kernel
private lemma qcla_adder_10_b_42 : checkBand512 qcla_adder_10_pairs qcla_adder_10_pow2 61 42 6 = true := by decide +kernel
private lemma qcla_adder_10_b_48 : checkBand512 qcla_adder_10_pairs qcla_adder_10_pow2 61 48 6 = true := by decide +kernel
private lemma qcla_adder_10_b_54 : checkBand512 qcla_adder_10_pairs qcla_adder_10_pow2 61 54 6 = true := by decide +kernel
private lemma qcla_adder_10_b_60 : checkBand512 qcla_adder_10_pairs qcla_adder_10_pow2 61 60 1 = true := by decide +kernel

theorem qcla_adder_10_upper_bound_proof :
    ∃ cols : List Nat, cols.length = 107 ∧ HasSameSignature 61 qcla_adder_10_target cols := by
  refine ⟨qcla_adder_10_opt, by decide +kernel, ?_⟩
  apply hasSameSignature_of_base512 (by decide +kernel)
  intro u v hu huv hv
  have hp := mkPairs_eq 61 (qcla_adder_10_opt ++ qcla_adder_10_target)
  by_cases h0 : u < 6
  · exact checkBand512_sound hp qcla_adder_10_pow2_eq qcla_adder_10_b_0 (by omega) (by omega) huv hv
  by_cases h1 : u < 12
  · exact checkBand512_sound hp qcla_adder_10_pow2_eq qcla_adder_10_b_6 (by omega) (by omega) huv hv
  by_cases h2 : u < 18
  · exact checkBand512_sound hp qcla_adder_10_pow2_eq qcla_adder_10_b_12 (by omega) (by omega) huv hv
  by_cases h3 : u < 24
  · exact checkBand512_sound hp qcla_adder_10_pow2_eq qcla_adder_10_b_18 (by omega) (by omega) huv hv
  by_cases h4 : u < 30
  · exact checkBand512_sound hp qcla_adder_10_pow2_eq qcla_adder_10_b_24 (by omega) (by omega) huv hv
  by_cases h5 : u < 36
  · exact checkBand512_sound hp qcla_adder_10_pow2_eq qcla_adder_10_b_30 (by omega) (by omega) huv hv
  by_cases h6 : u < 42
  · exact checkBand512_sound hp qcla_adder_10_pow2_eq qcla_adder_10_b_36 (by omega) (by omega) huv hv
  by_cases h7 : u < 48
  · exact checkBand512_sound hp qcla_adder_10_pow2_eq qcla_adder_10_b_42 (by omega) (by omega) huv hv
  by_cases h8 : u < 54
  · exact checkBand512_sound hp qcla_adder_10_pow2_eq qcla_adder_10_b_48 (by omega) (by omega) huv hv
  by_cases h9 : u < 60
  · exact checkBand512_sound hp qcla_adder_10_pow2_eq qcla_adder_10_b_54 (by omega) (by omega) huv hv
  · exact checkBand512_sound hp qcla_adder_10_pow2_eq qcla_adder_10_b_60 (by omega) (by omega) huv hv

end PdcPrimal
