import StringsIX.QtmCloseGrouped

/-! The fundamental column on the expanded sites restricts to
the product of the original spin gates times the scalar factors.
Here all identities include the zeros of those factors. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
namespace Expansion
open Function
variable {J : Type} (m : J → ℕ)

def expand (η : ℂ) (ξ : J → ℂ) (i : Points m) :=
  ξ i.1 + (2*(i.2.val:ℂ)+1-m i.1)*η

def origin (η : ℂ) (ξ : J → ℂ) (y : ℂ) (j : J) := (ξ j-y-m j*η)/2

theorem spacing (W : Q.Weights) (ξ : J → ℂ) (y : ℂ) (j : J) :
    Spaced W.η (origin m W.η ξ y j) (shifted W (expand m W.η ξ) 1 y) (sites m j) := by
  intro p i q he
  have hp : p.length < (sites m j).length := by simp [he]
  have hq : p.length < m j := by rwa [sites_length] at hp
  have hi : (sites m j)[p.length] = i := by
    have hopt := congrArg (fun l : List (Points m) => l[p.length]?) he
    change (sites m j)[p.length]? = (p ++ i::q)[p.length]? at hopt
    rw [List.getElem?_eq_getElem hp,List.getElem?_append_right le_rfl] at hopt
    simpa using hopt
  have hi' : (⟨j,⟨p.length,hq⟩⟩ : Points m) = i := by
    exact (List.getElem_ofFn ..).symm.trans hi
  rw [←hi']
  simp only [shifted,expand,origin,Nat.cast_one]
  ring

abbrev Joint := Bool → Vector m

variable [DecidableEq J]

def slice (j : J) (x : Config m) (g : Joint m) : Aux Unit := fun k r =>
  if hk : k < m j + 1 then g (r ()) (update x j ⟨k,hk⟩) else 0

def gateAt (η u : ℂ) (j : J) (g : Joint m) : Joint m := fun b x =>
  gate (m j) η u () (slice m j x g) (x j).val (fun _ => b)

def Rep (e : Aux (Points m)) (g : Joint m) (d : ℂ) :=
  ∀ (b : Bool) x, e b.toNat x = d * g b (coords m x)

theorem gateAt_scale (η u : ℂ) (j : J) (d : ℂ) (g : Joint m) (b : Bool) (x : Config m) :
    gateAt m η u j (d • g) b x = d * gateAt m η u j g b x := by
  simp only [gateAt,gate,slice,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> ring

theorem symm_slice {e : Aux (Points m)} {g : Joint m} {d : ℂ}
    (h : Rep m e g d) (j : J) (x : Points m → Bool) :
    Symmetric (sites m j) x e (slice m j (coords m x) (d • g)) := by
  intro y hy b
  have hk : down (sites m j) y < m j+1 := (coords m y j).isLt
  rw [h,slice,dite_eq_left hk]
  change _ = d*g b (update (coords m x) j (coords m y j))
  rw [coords_update m hy]

theorem restrict_site {e : Aux (Points m)} {g : Joint m} {d : ℂ}
    (h : Rep m e g d) {η u : ℂ} {v : Points m → ℂ} {j : J}
    (hm : 0 < m j) (hv : Spaced η u v (sites m j)) :
    Rep m (ordered sinh 1 η v (sites m j) e) (gateAt m η u j g) (scalar η u (m j) * d) := by
  intro b x
  rw [fuse (sites_nodup m j) (by rwa [sites_length]) hv (symm_slice m h j x) b,sites_length]
  change _ * gateAt m η u j (d • g) b (coords m x) = _
  rw [gateAt_scale,mul_assoc]

def product (η : ℂ) (u : J → ℂ) (a : List J) (g : Joint m) :=
  a.foldr (fun j => gateAt m η (u j) j) g

def coeff (η : ℂ) (u : J → ℂ) (a : List J) :=
  (a.map fun j => scalar η (u j) (m j)).prod

def entry (b : Bool) (w : Vector m) : Joint m := fun r x => if r=b then w x else 0

theorem restrict_product (hm : ∀ j, 0 < m j) {η : ℂ} {u : J → ℂ} {v : Points m → ℂ}
    (hv : ∀ j, Spaced η (u j) v (sites m j)) (a : List J) (b : Bool) (w : Vector m) :
    Rep m (ordered sinh 1 η v (blocks m a) (slot b.toNat (lift m w)))
      (product m η u a (entry m b w)) (coeff m η u a) := by
  induction a with
  | nil =>
    intro r x
    cases b <;> cases r <;> simp [ordered,blocks,product,slot,coeff,entry,lift]
  | cons j a ih =>
    rw [blocks_cons,ordered_append]
    exact restrict_site m ih (hm j) (hv j)

def raw (η : ℂ) (z : ℝ) (ξ : J → ℂ) (a : List J) (y : ℂ) (w : Vector m) : Vector m :=
  fun x =>
  twist z 1 * (product m η (origin m η ξ y) a (entry m false w) false x +
    exp z * product m η (origin m η ξ y) a (entry m true w) true x)

def divisor (η : ℂ) (ξ : J → ℂ) (a : List J) (y : ℂ) := coeff m η (origin m η ξ y) a

theorem restrict_column (hm : ∀ j, 0 < m j) (W : Q.Weights) (hw : W.s = sinh)
    (z : ℝ) (ξ : J → ℂ) (a : List J) (y : ℂ) (w : Vector m) :
    column W z (expand m W.η ξ) (blocks m a) 1 y (lift m w) =
      divisor m W.η ξ a y • lift m (raw m W.η z ξ a y w) := by
  funext x
  have hb (b : Bool) := restrict_product m hm (spacing m W ξ y) a b w b x
  have hf := hb false
  have ht := hb true
  simp only [Bool.toNat_false,Bool.toNat_true] at hf ht
  rw [column,hw,action,Finset.sum_range_succ,Finset.sum_range_one,hf,ht]
  simp only [pow_zero,one_mul,pow_one,Pi.smul_apply,smul_eq_mul]
  unfold divisor lift raw
  ring

end Expansion
#print axioms XXZ.StringsIX.QtmClose.Expansion.spacing
#print axioms XXZ.StringsIX.QtmClose.Expansion.symm_slice
#print axioms XXZ.StringsIX.QtmClose.Expansion.restrict_site
#print axioms XXZ.StringsIX.QtmClose.Expansion.restrict_product
#print axioms XXZ.StringsIX.QtmClose.Expansion.restrict_column
end XXZ.StringsIX.QtmClose
end
