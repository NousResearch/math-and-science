import Lemmas.HighestMiddleWitness
import Lemmas.HighestLowPairExact
namespace E6InstantonComplex.HB.Mid
def lp (a b : IX) : Low.ZList := Fin.addCases (m:=27) (n:=27) (fun x => Fin.addCases (m:=27) (n:=27) (fun _ => []) (fun y => Low.literal x y) b) (fun _ => []) a
def ft (u:Tr) := withAx (u.1 0) (lp (u.1 1) (u.1 2)) ++ RCSparse.scaleRow (-1) (withAx (u.1 1) (lp (u.1 0) (u.1 2))) ++ withAx (u.1 2) (lp (u.1 0) (u.1 1))
def ff (t:Nat) (w:ZList) := RCSparse.scaleRow (-2) (ft (dec t)) ++ RCSparse.bindRow w (fun k => ft (dec k))
def chk {n:Nat} (j:Fin 7) (T:Fin n → Nat) (t:Nat) := let w:=W j.val t; let r:=ff t w; w.all (fun p => valid j T p.1) && r.all (fun p => RCSparse.coeff r p.1 == 0)
lemma check_eq {n:Nat} (j:Fin 7) (T:Fin n → Nat) (t:Nat) : chk j T t = checkW j T t (W j.val t) := by
 have h : lp = pvec := by funext a b; unfold lp pvec; simp_rw [Low.literal_ok]
 have hh : ft = tri := by funext u; simp only [ft,tri,h]
 unfold chk checkW ff diff tot; rw [hh]
def passed {n:Nat} (j:Fin 7) (T:Fin n → Nat) (b c:IX) := !(0<b && b<c && highestWeight b + highestWeight c == (j.val:ℤ)-3) || chk j T (b.val*54+c.val)
lemma by_pass {n:Nat} (j:Fin 7) (T:Fin n → Nat) (h:∀ b c, passed j T b c = true) : rk (defect j) ≤ n := by
 apply upper_from T (W j.val); intro u
 let t := u.1.1; have h0 : t.1 0=0 := u.2
 have hb := t.2 (by decide : (0:Fin 3)<1); rw [h0] at hb; have hc := t.2 (by decide : (1:Fin 3)<2)
 have hw := u.1.2.1; change highestWeight (t.1 0) + (highestWeight (t.1 1) + highestWeight (t.1 2)) = (j.val:ℤ)-1 at hw; rw [h0,(highestWeight_top 0).2 rfl] at hw
 have e : enc t = (t.1 1).val*54+(t.1 2).val := by unfold enc; rw [h0]; simp
 have hh := h (t.1 1) (t.1 2); have hw' : highestWeight (t.1 1) + highestWeight (t.1 2) = (j.val:ℤ)-3 := by omega
 simp only [passed,decide_eq_true hb,decide_eq_true hc,Bool.true_and,hw',beq_self_eq_true,Bool.not_true,Bool.false_or] at hh
 change checkW j T (enc t) (W j.val (enc t)) = true; rw [←check_eq,e]; exact hh
set_option maxHeartbeats 60000000
set_option maxRecDepth 8000
set_option Elab.async false
lemma pass2 : ∀ b c : IX, passed 2 twoT b c = true := by intro b; fin_cases b <;> decide +kernel
lemma pass3 : ∀ b c : IX, passed 3 threeT b c = true := by intro b; fin_cases b <;> decide +kernel
theorem upper (j : Fin 7) (h : j=2 ∨ j=3) : rk (defect j) ≤ expected j := by rcases h with rfl|rfl; exact by_pass 2 twoT pass2; exact by_pass 3 threeT pass3
end E6InstantonComplex.HB.Mid
