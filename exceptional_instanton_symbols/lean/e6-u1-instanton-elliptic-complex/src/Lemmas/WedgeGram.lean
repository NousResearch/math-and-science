import Lemmas.WedgeGapAnalytic
import Lemmas.WedgeGramQuartic
import Lemmas.TraceProjectionBound
namespace E6InstantonComplex

theorem wedgeFrameCertificate : WedgeFrameIdentity := wgFrame_of_quartic wgQuartic

theorem gramGapTwo (ξ : V) (v : Q2) (hv : v ∈ (d1 ξ).rangeᗮ) : (17/45 : ℝ) * ‖ξ‖^2 * ‖v‖^2 ≤ ‖d2 ξ v‖^2 :=
  gramGapTwo_of_certificates wedgeFrameCertificate ξ (traceProjectionBound ξ) v hv
end E6InstantonComplex
