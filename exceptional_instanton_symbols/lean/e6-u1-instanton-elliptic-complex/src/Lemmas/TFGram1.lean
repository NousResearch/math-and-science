import Lemmas.TraceGramCertificate
namespace E6InstantonComplex
set_option maxHeartbeats 12000000 in
lemma tfGram1 : TFGramBlock 1 := by
  intro n; fin_cases n <;> decide +kernel
end E6InstantonComplex
