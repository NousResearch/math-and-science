import Lemmas.FastCheck

namespace PdcPrimal

def qcla_mod_7_block2_opt : List Nat := [
  8192, 16512, 2621568, 1048576, 3532306, 4515448, 16777216, 33554432,
  54132978, 59248640, 82904233, 82905641, 82928681, 82930345, 134241071, 146094377,
  994510492, 1005741210, 2894495978, 2894397674, 2898165866, 2898067562, 21172191283, 25436688392,
  25435371034, 29961315915, 34225845872, 34228736098, 424954529027, 424966284259, 291792876474, 291797767514,
  489962079278, 489962079279, 489973441230, 489973441231, 386571597432, 386576617624, 528280977472, 528292865696,
  759326631763, 768250183979, 100889584034470, 100889584034528, 295283567579193, 295283890061578, 296550901531569, 296589378848691,
  310561098303357, 310599557104511, 311454262977474, 311454585729777, 328415081448221, 328445019379244, 349039842645731, 349069761627090,
  470809154667266, 470809154667267, 470847678207538, 470847678207539, 791974820275787, 792722974769473, 805331889715002, 805700493250608,
  1196844330844428, 1200448155674510, 1200697420871453, 1205038992488085, 1205308542189588, 1209213243490716, 1210261351527941, 1213804887380103,
  9583958327496794, 9583958326015560, 9583961278189906, 9583961280902976, 20419628301833569, 20419628301834081, 20419628309493095, 20419628309493607,
  54777922572059694, 54777922572059752, 54777922577523208, 54777922577523278, 108945943656924322, 108945943656924388, 109025373998900772, 109025373998900834,
  180144513375797312, 180144513375797314, 180144513387685408, 180144513387685410, 352195905124503921, 352195907005583481, 353898456795739705, 353898457066338097,
  356003754608785038, 356003755948799878, 358822378761582548, 358822379568920284
]

private def qcla_mod_7_block2_pow2 : Array Nat := #[
  1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288,
  1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824,
  2147483648, 4294967296, 8589934592, 17179869184, 34359738368, 68719476736, 137438953472, 274877906944, 549755813888,
  1099511627776, 2199023255552, 4398046511104, 8796093022208, 17592186044416, 35184372088832, 70368744177664,
  140737488355328, 281474976710656, 562949953421312, 1125899906842624, 2251799813685248, 4503599627370496,
  9007199254740992, 18014398509481984, 36028797018963968, 72057594037927936, 144115188075855872, 288230376151711744
]

private lemma qcla_mod_7_block2_pow2_eq : ∀ i : Nat, i < 59 → qcla_mod_7_block2_pow2.getD i 0 = 2 ^ i := by
  have h : (List.range 59).all (fun i => qcla_mod_7_block2_pow2.getD i 0 == 2 ^ i) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h

private def qcla_mod_7_block2_pairs : List (Nat × Nat) := mkPairs 59 (qcla_mod_7_block2_opt ++ qcla_mod_7_block2_target)

private lemma qcla_mod_7_block2_b_0  : checkBand512 qcla_mod_7_block2_pairs qcla_mod_7_block2_pow2 59 0  6 = true := by decide +kernel
private lemma qcla_mod_7_block2_b_6  : checkBand512 qcla_mod_7_block2_pairs qcla_mod_7_block2_pow2 59 6  6 = true := by decide +kernel
private lemma qcla_mod_7_block2_b_12 : checkBand512 qcla_mod_7_block2_pairs qcla_mod_7_block2_pow2 59 12 6 = true := by decide +kernel
private lemma qcla_mod_7_block2_b_18 : checkBand512 qcla_mod_7_block2_pairs qcla_mod_7_block2_pow2 59 18 6 = true := by decide +kernel
private lemma qcla_mod_7_block2_b_24 : checkBand512 qcla_mod_7_block2_pairs qcla_mod_7_block2_pow2 59 24 6 = true := by decide +kernel
private lemma qcla_mod_7_block2_b_30 : checkBand512 qcla_mod_7_block2_pairs qcla_mod_7_block2_pow2 59 30 6 = true := by decide +kernel
private lemma qcla_mod_7_block2_b_36 : checkBand512 qcla_mod_7_block2_pairs qcla_mod_7_block2_pow2 59 36 6 = true := by decide +kernel
private lemma qcla_mod_7_block2_b_42 : checkBand512 qcla_mod_7_block2_pairs qcla_mod_7_block2_pow2 59 42 6 = true := by decide +kernel
private lemma qcla_mod_7_block2_b_48 : checkBand512 qcla_mod_7_block2_pairs qcla_mod_7_block2_pow2 59 48 6 = true := by decide +kernel
private lemma qcla_mod_7_block2_b_54 : checkBand512 qcla_mod_7_block2_pairs qcla_mod_7_block2_pow2 59 54 5 = true := by decide +kernel

theorem qcla_mod_7_block2_upper_bound_proof :
    ∃ cols : List Nat, cols.length = 100 ∧ HasSameSignature 59 qcla_mod_7_block2_target cols := by
  refine ⟨qcla_mod_7_block2_opt, by decide +kernel, ?_⟩
  apply hasSameSignature_of_base512 (by decide +kernel)
  intro u v hu huv hv
  have hp := mkPairs_eq 59 (qcla_mod_7_block2_opt ++ qcla_mod_7_block2_target)
  by_cases h0 : u < 6
  · exact checkBand512_sound hp qcla_mod_7_block2_pow2_eq qcla_mod_7_block2_b_0 (by omega) (by omega) huv hv
  by_cases h1 : u < 12
  · exact checkBand512_sound hp qcla_mod_7_block2_pow2_eq qcla_mod_7_block2_b_6 (by omega) (by omega) huv hv
  by_cases h2 : u < 18
  · exact checkBand512_sound hp qcla_mod_7_block2_pow2_eq qcla_mod_7_block2_b_12 (by omega) (by omega) huv hv
  by_cases h3 : u < 24
  · exact checkBand512_sound hp qcla_mod_7_block2_pow2_eq qcla_mod_7_block2_b_18 (by omega) (by omega) huv hv
  by_cases h4 : u < 30
  · exact checkBand512_sound hp qcla_mod_7_block2_pow2_eq qcla_mod_7_block2_b_24 (by omega) (by omega) huv hv
  by_cases h5 : u < 36
  · exact checkBand512_sound hp qcla_mod_7_block2_pow2_eq qcla_mod_7_block2_b_30 (by omega) (by omega) huv hv
  by_cases h6 : u < 42
  · exact checkBand512_sound hp qcla_mod_7_block2_pow2_eq qcla_mod_7_block2_b_36 (by omega) (by omega) huv hv
  by_cases h7 : u < 48
  · exact checkBand512_sound hp qcla_mod_7_block2_pow2_eq qcla_mod_7_block2_b_42 (by omega) (by omega) huv hv
  by_cases h8 : u < 54
  · exact checkBand512_sound hp qcla_mod_7_block2_pow2_eq qcla_mod_7_block2_b_48 (by omega) (by omega) huv hv
  · exact checkBand512_sound hp qcla_mod_7_block2_pow2_eq qcla_mod_7_block2_b_54 (by omega) (by omega) huv hv

end PdcPrimal
