import Lemmas.QcDelChecked
namespace E7Su8InstantonComplex.QcDelSum
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option Elab.async false
def slice (j : ℕ) := (hh.drop (j*5)).take 5
def check (j : ℕ) := ((slice j).all goodrow,((slice j).map row).sum)
macro "del_batch" h:ident j:num n:num : command => `(private theorem $h : check $j = (true,$n) := by decide +kernel)
del_batch h0 0 63
del_batch h1 1 1664
del_batch h2 2 28665
del_batch h3 3 2208
del_batch h4 4 60264
del_batch h5 5 23058
del_batch h6 6 9532
del_batch h7 7 456
del_batch h8 8 8976
del_batch h9 9 5064
del_batch h10 10 1128
del_batch h11 11 0
del_batch h12 12 0
del_batch h13 13 0
private def js : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
private theorem flat : (js.map slice).flatten = hh := by decide +kernel
attribute [local irreducible] hist hh tab rest score slice row
private theorem nums : js.map check = [(true,63),(true,1664),(true,28665),(true,2208),(true,60264),(true,23058),(true,9532),(true,456),(true,8976),(true,5064),(true,1128),(true,0),(true,0),(true,0)] := by simp only [js,List.map_cons,List.map_nil,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13]
private lemma good : hh.all goodrow = true := by
  rw [←flat,List.all_flatten,List.all_map]; have he : (js.map check).all Prod.fst = true := by rw [nums]; decide
  simpa only [List.all_map,Function.comp_def,check] using he
private lemma tot : (hh.map row).sum = 141078 := by
  rw [←flat,List.map_flatten,List.sum_flatten,List.map_map,List.map_map]; have he : ((js.map check).map Prod.snd).sum = 141078 := by rw [nums]; decide
  simpa only [List.map_map,Function.comp_def,check] using he
lemma conditional (hr : qcAllDel rest) : qcOrbitTotal true = 141078 := by
  rw [orbit_weighted,weighted,hh_eq,←tot]; apply congrArg List.sum; apply List.map_congr_left; intro p hp
  unfold row; congr 1; apply congrArg List.sum; apply List.map_congr_left; intro q hq
  have Hp := List.all_eq_true.mp good p hp
  unfold goodrow at Hp
  have H := of_decide_eq_true (List.all_eq_true.mp Hp q hq)
  rw [score_right H.1 H.2 hr]
end E7Su8InstantonComplex.QcDelSum
