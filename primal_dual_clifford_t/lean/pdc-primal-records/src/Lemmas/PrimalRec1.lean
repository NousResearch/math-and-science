import Lemmas.FastCheck

namespace PdcPrimal

def hamming_15_high_block8_opt : List Nat := [
  12288, 17068526, 17080853, 17240698, 17285505, 33645568, 33649692, 84133393,
  84137485, 95979166, 95983234, 117785943, 117790027, 234886850, 235058671, 235107670,
  369167492, 369221503, 369320142, 369341237, 386453665, 386523007, 386946131, 387013517,
  390523870, 390587392, 391958685, 392027971, 2225201802, 3317476519, 23936447953, 25025608700,
  313140518323, 334986074868, 689990340275, 711634569716, 162130583271377791, 162130583271390079, 3188606254238, 3191993743328,
  3213453058784, 3213453062908, 3247257750760, 3247257754868, 3247978955150, 3247978959250, 4288117860828, 4291505218210,
  4402655629203, 4402655633295, 7610778256514, 7610778260638, 13204503552951, 13208092371145, 13237755950569, 13243290795671,
  13358904036061, 13361821761955, 14491533892061, 14496666210979, 32987993746866, 33009168214773, 33984243003551, 34005481404376,
  18579650818706237, 18579650818710305, 18579650818731825, 18579650818735917, 18784056800431156, 18784056800421936, 18844448687474287, 18844448687465067,
  146367009768749372, 150886998973088323, 146578094122292806, 151098083598236965, 151237824400628318, 151308215023953208, 152082249330756170, 152152639954089260,
  183818574833944694, 183818574833956982, 152294373856641611, 201833969757865749, 201833969757878037, 152505458481790253, 22274903090158853, 22274903090149633,
  22355292178007874, 22355292177998662, 82487583218106936, 82487583218119224, 10642070219777313, 156797951876572027, 157009079716662273
]

private def hamming_15_high_block8_pow2 : Array Nat := #[
  1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288,
  1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824,
  2147483648, 4294967296, 8589934592, 17179869184, 34359738368, 68719476736, 137438953472, 274877906944, 549755813888,
  1099511627776, 2199023255552, 4398046511104, 8796093022208, 17592186044416, 35184372088832, 70368744177664,
  140737488355328, 281474976710656, 562949953421312, 1125899906842624, 2251799813685248, 4503599627370496,
  9007199254740992, 18014398509481984, 36028797018963968, 72057594037927936, 144115188075855872
]

private lemma hamming_15_high_block8_pow2_eq : ∀ i : Nat, i < 58 → hamming_15_high_block8_pow2.getD i 0 = 2 ^ i := by
  have h : (List.range 58).all (fun i => hamming_15_high_block8_pow2.getD i 0 == 2 ^ i) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h

private def hamming_15_high_block8_pairs : List (Nat × Nat) := mkPairs 58 (hamming_15_high_block8_opt ++ hamming_15_high_block8_target)

private lemma hamming_15_high_block8_b_0  : checkBand512 hamming_15_high_block8_pairs hamming_15_high_block8_pow2 58 0  6 = true := by decide +kernel
private lemma hamming_15_high_block8_b_6  : checkBand512 hamming_15_high_block8_pairs hamming_15_high_block8_pow2 58 6  6 = true := by decide +kernel
private lemma hamming_15_high_block8_b_12 : checkBand512 hamming_15_high_block8_pairs hamming_15_high_block8_pow2 58 12 6 = true := by decide +kernel
private lemma hamming_15_high_block8_b_18 : checkBand512 hamming_15_high_block8_pairs hamming_15_high_block8_pow2 58 18 6 = true := by decide +kernel
private lemma hamming_15_high_block8_b_24 : checkBand512 hamming_15_high_block8_pairs hamming_15_high_block8_pow2 58 24 6 = true := by decide +kernel
private lemma hamming_15_high_block8_b_30 : checkBand512 hamming_15_high_block8_pairs hamming_15_high_block8_pow2 58 30 6 = true := by decide +kernel
private lemma hamming_15_high_block8_b_36 : checkBand512 hamming_15_high_block8_pairs hamming_15_high_block8_pow2 58 36 6 = true := by decide +kernel
private lemma hamming_15_high_block8_b_42 : checkBand512 hamming_15_high_block8_pairs hamming_15_high_block8_pow2 58 42 6 = true := by decide +kernel
private lemma hamming_15_high_block8_b_48 : checkBand512 hamming_15_high_block8_pairs hamming_15_high_block8_pow2 58 48 6 = true := by decide +kernel
private lemma hamming_15_high_block8_b_54 : checkBand512 hamming_15_high_block8_pairs hamming_15_high_block8_pow2 58 54 4 = true := by decide +kernel

theorem hamming_15_high_block8_upper_bound_proof :
    ∃ cols : List Nat, cols.length = 95 ∧ HasSameSignature 58 hamming_15_high_block8_target cols := by
  refine ⟨hamming_15_high_block8_opt, by decide +kernel, ?_⟩
  apply hasSameSignature_of_base512 (by decide +kernel)
  intro u v hu huv hv
  have hp := mkPairs_eq 58 (hamming_15_high_block8_opt ++ hamming_15_high_block8_target)
  by_cases h0 : u < 6
  · exact checkBand512_sound hp hamming_15_high_block8_pow2_eq hamming_15_high_block8_b_0 (by omega) (by omega) huv hv
  by_cases h1 : u < 12
  · exact checkBand512_sound hp hamming_15_high_block8_pow2_eq hamming_15_high_block8_b_6 (by omega) (by omega) huv hv
  by_cases h2 : u < 18
  · exact checkBand512_sound hp hamming_15_high_block8_pow2_eq hamming_15_high_block8_b_12 (by omega) (by omega) huv hv
  by_cases h3 : u < 24
  · exact checkBand512_sound hp hamming_15_high_block8_pow2_eq hamming_15_high_block8_b_18 (by omega) (by omega) huv hv
  by_cases h4 : u < 30
  · exact checkBand512_sound hp hamming_15_high_block8_pow2_eq hamming_15_high_block8_b_24 (by omega) (by omega) huv hv
  by_cases h5 : u < 36
  · exact checkBand512_sound hp hamming_15_high_block8_pow2_eq hamming_15_high_block8_b_30 (by omega) (by omega) huv hv
  by_cases h6 : u < 42
  · exact checkBand512_sound hp hamming_15_high_block8_pow2_eq hamming_15_high_block8_b_36 (by omega) (by omega) huv hv
  by_cases h7 : u < 48
  · exact checkBand512_sound hp hamming_15_high_block8_pow2_eq hamming_15_high_block8_b_42 (by omega) (by omega) huv hv
  by_cases h8 : u < 54
  · exact checkBand512_sound hp hamming_15_high_block8_pow2_eq hamming_15_high_block8_b_48 (by omega) (by omega) huv hv
  · exact checkBand512_sound hp hamming_15_high_block8_pow2_eq hamming_15_high_block8_b_54 (by omega) (by omega) huv hv

end PdcPrimal
