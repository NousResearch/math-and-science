import Lemmas.HighestLowCache
namespace E6InstantonComplex.HB.Low
def pfWith (p : J → J → ZList) (a b : IX) : ZList := Fin.addCases (m:=27) (n:=27) (fun x => Fin.addCases (m:=27) (n:=27) (fun _ => []) (fun y => p x y) b) (fun _ => []) a
def prWith (p : J → J → ZList) (a b : IX) : ZList := pfWith p a b ++ RCSparse.scaleRow (-1) (pfWith p b a)
def rowWith (p : J → J → ZList) (u : Tr) : LRow := axR (u.1 0) (prWith p (u.1 1) (u.1 2)) ++ RCSparse.scaleRow (-1) (axR (u.1 1) (prWith p (u.1 0) (u.1 2))) ++ axR (u.1 2) (prWith p (u.1 0) (u.1 1))
def pass (p : J → J → ZList) (b c : IX) : Bool := zeros (rowWith p (target b c) ++ RCSparse.scaleRow (-1) (RCSparse.bindRow (witness b c) (rowWith p)))
set_option maxHeartbeats 60000000
set_option maxRecDepth 8000
set_option Elab.async false
theorem pass_literal : ∀ b c : IX, active b c → pass literal b c = true := by intro b; fin_cases b <;> decide +kernel
end E6InstantonComplex.HB.Low
