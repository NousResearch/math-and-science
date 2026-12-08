import Lemmas.RankSnapshots
namespace E7Su8InstantonComplex.LowRankCert
abbrev prefixState (mat : List Row) (n : ℕ) := build 1024 ∅ (mat.take n)
lemma first_snapshot (mat : List Row) : (prefixState mat 0).map frozen = some Snapshot.nil := rfl
lemma advance {m : List Row} {n k : ℕ} {s u : Snapshot} (h : (prefixState m n).map frozen = some s) (e : (build 1024 (load s (certified_chunk h)) ((m.drop n).take k)).map frozen = some u) : (prefixState m (n+k)).map frozen = some u := by
  unfold prefixState; rw [List.take_add,build_append]; exact resume_chunk h e
lemma finish {m : List Row} {n r : ℕ} {s : Snapshot} (h : (prefixState m n).map frozen = some s) (len : m.length ≤ n) (e : (if good (load s (certified_chunk h)) then some (load s (certified_chunk h)).size else none) = some r) : rank? 1024 m = some r := by
  unfold prefixState at h; rw [List.take_of_length_le len] at h
  unfold rank?; cases hb : build 1024 ∅ m with
  | none => rw [hb] at h; contradiction
  | some t => have ht : frozen t = s := by simpa [hb] using h
              simpa only [load_frozen t ht, Option.bind_some] using e
end E7Su8InstantonComplex.LowRankCert
