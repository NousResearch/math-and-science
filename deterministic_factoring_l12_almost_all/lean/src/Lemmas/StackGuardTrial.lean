import Lemmas.StackGuardCurve
namespace V7.GuardNat
theorem foldMap {α β γ : Type} (j : α → γ) (f : α → β → Except ℕ α) (g : γ → β → Except ℕ γ) (h : ∀ a b, (f a b).map j = g (j a) b) (xs : List β) (a : α) : (xs.foldlM f a).map j = xs.foldlM g (j a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => simp only [List.foldlM_cons];apply bindMap j j _ _ (h a b);exact ih

def yieldCast {α γ : Type} (j : α → γ) : ForInStep α → ForInStep γ | .yield a => .yield (j a) | .done a => .done (j a)
theorem forMap {α β γ : Type} (j : α → γ) (f : β → α → Except ℕ (ForInStep α)) (g : β → γ → Except ℕ (ForInStep γ)) (h : ∀ a b, (f b a).map (yieldCast j) = g b (j a)) (xs : List β) (a : α) : (forIn xs a f : Except ℕ α).map j = forIn xs (j a) g := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    rw [List.forIn_cons,List.forIn_cons];apply bindMap (yieldCast j) j _ _ (h a b)
    intro z;cases z with | yield v => exact ih v | done v => rfl

def body (N a b n : ℕ) (rs : List ℕ) (Q : Point) : Except ℕ Point := do
  let mut P := Q
  for r in rs do
    if r % 2 = 1 then
      for _ in List.range n do
        P ← r.bits.reverse.tail.foldlM (curve N a b P) P
  return P

theorem bodyEq {N : ℕ} (hN:1<N) (a b n : ℕ) (rs : List ℕ) (Q : Point) : (body N a b n rs Q).map (pointCast N) = guardBody (a:ZMod N) b n rs (pointCast N Q) := by
  unfold body guardBody
  apply bindMap (pointCast N) (pointCast N) _ _ _ _ _ (fun _ => rfl)
  apply forMap;intro P r
  by_cases ho : r%2=1
  · simp only [ite_eq_left ho];apply bindMap (pointCast N) (yieldCast (pointCast N)) _ _ _ _ _ (fun _ => rfl)
    apply forMap;intro T i
    apply bindMap (pointCast N) (yieldCast (pointCast N)) _ _ _ _ _ (fun _ => rfl)
    exact foldMap _ _ _ (curveEq hN a b T) _ T
  · simp only [ite_eq_right ho];rfl

private def pre (N : ℕ) (ds : List ℕ) : Except ℕ PUnit :=
  forIn ds PUnit.unit fun d _ => do
    let _ ← inverse N d
    pure (ForInStep.yield PUnit.unit)
private def preZ {N : ℕ} (ds : List (ZMod N)) : Except ℕ PUnit :=
  forIn ds PUnit.unit fun d _ => do
    let _ ← V7.guard d
    pure (ForInStep.yield PUnit.unit)
private theorem preEq {N : ℕ} (hN : 1<N) (ds : List ℕ) : pre N ds = preZ (ds.map (fun d : ℕ => (d:ZMod N))) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [pre,preZ,List.map_cons,List.forIn_cons] at ih ⊢
    cases H : inverse N d with
    | error e => have H' := inverseEq hN d;rw [H] at H';rw [← H'];rfl
    | ok u => have H' := inverseEq hN d;rw [H] at H';rw [← H'];exact ih

def errOutput {α : Type} : Except ℕ α → ℕ | .error d => d | .ok _ => 0
def run (N U n s a j u : ℕ) : ℕ :=
  let x := mul N s (mul N j j)
  let y := mul N (mul N s j) u
  let b := sub N (sub N (mul N s (mul N u u)) (mul N x x)) (mul N a x)
  let ds := [x,mul N 2 y,b,sub N (mul N a a) (mul N 4 b)]
  errOutput (pre N ds >>= fun _ => body N a b (n+2) (List.range' 3 (U-2)) (x,y))

theorem trialEq {N : ℕ} (hN : 1<N) (U n s a j u : ℕ) : run N U n s a j u = V7.trial N U n s a j u := by
  let x := mul N s (mul N j j)
  let y := mul N (mul N s j) u
  let b := sub N (sub N (mul N s (mul N u u)) (mul N x x)) (mul N a x)
  let ds := [x,mul N 2 y,b,sub N (mul N a a) (mul N 4 b)]
  let E := pre N ds >>= fun _ => body N a b (n+2) (List.range' 3 (U-2)) (x,y)
  let F := preZ (ds.map (fun d : ℕ => (d:ZMod N))) >>= fun _ => guardBody (a:ZMod N) (b:ZMod N) (n+2) (List.range' 3 (U-2)) (pointCast N (x,y))
  have he : E.map (pointCast N) = F := by
    change ((_ >>= _):Except ℕ Point).map _ = (_ >>= _)
    apply bindMap id (pointCast N) (pre N ds) _ _ _ _ (fun _ => bodyEq hN ..)
    rw [preEq hN];cases preZ (ds.map (fun d : ℕ => (d:ZMod N))) <;> rfl
  have H : errOutput E = errOutput F := by rw [←he];cases E <;> rfl
  change errOutput E = _;rw [H];dsimp only [F]
  have hn : 0<N := by omega
  simp only [V7.trial,Id.run,b,x,y,ds,List.map_cons,List.map_nil,pointCast,cast_sub hn,cast_mul,Nat.cast_ofNat,pow_two,guardBody,preZ,bind_pure,bind_pure_comp]
  symm;split <;> rename_i hh <;> rw [hh] <;> rfl
end V7.GuardNat
