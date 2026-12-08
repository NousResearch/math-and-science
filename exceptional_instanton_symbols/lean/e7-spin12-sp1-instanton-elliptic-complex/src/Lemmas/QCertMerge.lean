import Lemmas.QCertRows
namespace E7Spin12Sp1InstantonComplex
private def qScale (a : ℤ) (r : QcRow) : QcRow := if a=1 then r else r.map fun p => (p.1,a*p.2)
private def qPut (k : IncTuple 4) (v : ℤ) (r : QcRow) := if v=0 then r else (k,v)::r
private def qCur (a b : ℤ) (p : IncTuple 4 × ℤ) (ps : QcRow) (next : QcRow → QcRow) : QcRow → QcRow
  | [] => qScale a (p::ps)
  | q::qs => if p.1=q.1 then qPut p.1 (a*p.2+b*q.2) (next qs) else if qcCode p.1 < qcCode q.1 then (p.1,a*p.2)::next (q::qs) else (q.1,b*q.2)::qCur a b p ps next qs
def qcMerge (a b : ℤ) : QcRow → QcRow → QcRow
  | [],ys => qScale b ys
  | p::ps,ys => qCur a b p ps (qcMerge a b ps) ys
private lemma valScale (a : ℤ) (r : QcRow) (t : IncTuple 4) : qcVal (qScale a r) t = a * qcVal r t := by
  unfold qScale; split; simp_all
  induction r with
  | nil => simp [qcVal]
  | cons p r ih => simp only [List.map_cons,qcVal,ih]; split <;> ring
private lemma valPut (k t : IncTuple 4) (v : ℤ) (r : QcRow) : qcVal (qPut k v r) t = (if k=t then v else 0)+qcVal r t := by by_cases hv : v=0 <;> simp [hv,qPut,qcVal]
private theorem merge_val (a b : ℤ) (xs ys : QcRow) (t : IncTuple 4) : qcVal (qcMerge a b xs ys) t = a*qcVal xs t + b*qcVal ys t := by
  induction xs generalizing ys with
  | nil => simp [qcMerge,qcVal,valScale]
  | cons p ps ih =>
    simp only [qcMerge]; induction ys with
    | nil => simp [qCur,valScale,qcVal]
    | cons q qs rec =>
      simp only [qCur]; split <;> rename_i h
      · rw [valPut,ih,qcVal,qcVal]; rw [h]; split <;> ring
      · split
        · rw [qcVal,ih]; simp only [qcVal]; split_ifs <;> ring
        · rw [qcVal,rec]; simp only [qcVal]; split_ifs <;> ring
theorem qc_merge_vec (a b : ℤ) (xs ys : QcRow) : qcVec (qcMerge a b xs ys) = (a:ℂ) • qcVec xs + (b:ℂ) • qcVec ys := by ext t; simp [qcVec,merge_val,smul_eq_mul]
end E7Spin12Sp1InstantonComplex
