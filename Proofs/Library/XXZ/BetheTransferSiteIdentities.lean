import XXZ.BetheReflectionEquation
import XXZ.FcTransferSites

/-! The nonuniform double row has a scalar value at the regular spectral
parameter, before imposing any equations on the site shifts. The two terms
of the scalar transfer formula also obey the site inversion relation. -/

noncomputable section
open Complex Finset
open scoped BigOperators

namespace XXZ.Bethe

def siteUnitarityFactor (η d : ℂ) := 1 - (sinh d / sinh η)^2

section
variable {I : Type*} [DecidableEq I]

theorem localR_regular (i j : I) {η : ℂ} (hη : Complex.sinh η ≠ 0) (w : SpinAmplitudes I) :
    localR i j η 0 w = swapSpin i j w := by
  funext x
  by_cases eq : x i = x j
  · have hx : x ∘ Equiv.swap i j = x := funext (Equiv.apply_swap_eq_self eq)
    simp [localR, swapSpin, eq, hx, hη]
  · simp [localR, eq]

private theorem localR_scale (a b : I) (η u k : ℂ) (w : SpinAmplitudes I) :
    localR a b η u (fun x => k*w x) = fun x => k * localR a b η u w x := by
  funext x
  by_cases e : x a = x b <;> simp [localR, swapSpin, e] <;> ring

theorem localR_opposite_shifts (a b : I) {η : ℂ} (hη : sinh η ≠ 0)
    (v : ℂ) (w : SpinAmplitudes I) :
    localR a b η (-v) (localR a b η v w) = fun x => siteUnitarityFactor η v*w x := by
  funext x
  by_cases e : x a = x b
  · simp only [localR, ite_eq_left e, siteUnitarityFactor]
    have wgt := XXZ.BetheFusion.weight_identity v η
    have cv : -v+η = -(v-η) := by ring
    rw [cv, sinh_neg]
    have D : -sinh (v-η) * sinh (v+η) = sinh η^2 - sinh v^2 := by linear_combination wgt
    calc
      _ = (-sinh (v-η) * sinh (v+η)) / sinh η^2 * w x := by ring
      _ = _ := by rw [D]; field_simp [hη]
  · have es : (x ∘ Equiv.swap a b) a ≠ (x ∘ Equiv.swap a b) b := by
      simpa [Function.comp_def] using Ne.symm e
    have ss : (x ∘ Equiv.swap a b) ∘ Equiv.swap a b = x :=
      funext fun j => congrArg x (Equiv.swap_apply_self a b j)
    simp only [localR, ite_eq_right e, swapSpin, ite_eq_right es, ss, sinh_neg, siteUnitarityFactor]
    ring

theorem inhomogeneousSpinRow_spectral_zero (a : I) {η : ℂ} (hη : sinh η≠0)
    (δ : I → ℂ) (bs : List I) (w : SpinAmplitudes I) :
    inhomogeneousSpinRow a η δ bs 0 w =
      fun x => (bs.map (fun j => siteUnitarityFactor η (δ j))).prod*w x := by
  induction bs generalizing w with
  | nil => simp [inhomogeneousSpinRow]
  | cons b bs ih =>
    simp only [inhomogeneousSpinRow, zero_sub, zero_add, List.map_cons, List.prod_cons, ih,
      localR_scale, localR_opposite_shifts a b hη]
    funext x
    ring

end

theorem inhomogeneousSectorTransfer_spectral_zero (L M : ℕ) {η : ℂ}
    (hη : sinh η≠0) (δ : Fin L → ℂ) :
    inhomogeneousSectorTransfer L M η δ 0 =
      (2 * ∏ j, siteUnitarityFactor η (δ j)) • (1 : Matrix (Sector L M) (Sector L M) ℂ) := by
  classical
  have bi : Function.Injective (@sectorBits L M) := by
    intro s t h
    apply Subtype.ext
    ext j
    simpa [sectorBits] using congrFun h j
  ext s t
  simp [inhomogeneousSectorTransfer, partialTrace, inhomogeneousSpinRow_spectral_zero none hη,
    Function.comp_def, auxKet, addAux, basisAmplitude, bi.eq_iff, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp_all [List.prod_ofFn, two_mul]

section Inversion

variable {I : Type*} [DecidableEq I]

private theorem row_scale (a : I) (η u : ℂ) (δ : I → ℂ) (bs : List I)
    (k : ℂ) (w : SpinAmplitudes I) :
    inhomogeneousSpinRow a η δ bs u (fun x => k*w x) =
      fun x => k * inhomogeneousSpinRow a η δ bs u w x := by
  induction bs generalizing w with
  | nil => rfl
  | cons b bs ih =>
    simp only [inhomogeneousSpinRow, localR_scale, ih]

def doubleRowFactor (η u : ℂ) (δ : I → ℂ) (bs : List I) : ℂ :=
  (bs.map fun b => siteUnitarityFactor η (u-δ b) * siteUnitarityFactor η (u+δ b)).prod

theorem inhomogeneousSpinRow_inverse (a : I) {η : ℂ} (hη : sinh η ≠ 0)
    (u : ℂ) (δ : I → ℂ) (bs : List I) (w : SpinAmplitudes I) :
    inhomogeneousSpinRow a η δ bs (-u) (inhomogeneousSpinRow a η δ bs u w) =
      fun x => doubleRowFactor η u δ bs * w x := by
  induction bs generalizing w with
  | nil => simp [inhomogeneousSpinRow, doubleRowFactor]
  | cons b bs ih =>
    simp only [inhomogeneousSpinRow]
    rw [show -u+δ b = -(u-δ b) by ring, show -u-δ b = -(u+δ b) by ring,
      localR_opposite_shifts a b hη, row_scale, ih, localR_scale, localR_scale,
      localR_opposite_shifts a b hη]
    funext x
    simp only [doubleRowFactor, List.map_cons, List.prod_cons]
    ring

private theorem swap_localR (a b i j : I) (η u : ℂ) (w : SpinAmplitudes I) :
    swapSpin a b (localR i j η u w) =
      localR (Equiv.swap a b i) (Equiv.swap a b j) η u (swapSpin a b w) := by
  let e := Equiv.swap a b
  have he : (e.trans (Equiv.swap i j)).trans e = Equiv.swap (e i) (e j) := by
    simpa [e] using (Equiv.symm_trans_swap_trans i j e)
  funext x
  simp only [localR, swapSpin, Function.comp_apply]
  split_ifs
  · rfl
  · congr 1
    apply congrArg w
    funext k
    apply congrArg x
    have h := Equiv.congr_fun he (e k)
    simpa [e] using h

private def auxSlice (b : Bool) (v : SpinAmplitudes (Option I)) : SpinAmplitudes I :=
  fun x => v (addAux b x)

private theorem slice_localR (b : Bool) (j k : I) (η u : ℂ)
    (w : SpinAmplitudes (Option I)) :
    auxSlice b (localR (some j) (some k) η u w) =
      localR j k η u (auxSlice b w) := by
  funext x
  have hs : addAux b x ∘ Equiv.swap (some j) (some k) = addAux b (x ∘ Equiv.swap j k) := by
    funext v
    cases v with
    | none => simp [addAux, Equiv.swap_apply_of_ne_of_ne]
    | some i =>
      by_cases hj : i=j
      · subst i; simp [addAux]
      · by_cases hk : i=k
        · subst i; simp [addAux]
        · simp [addAux, Equiv.swap_apply_of_ne_of_ne,hj,hk]
  simp only [auxSlice, localR, addAux, swapSpin, hs]

private theorem slice_swap_row (j : I) (η u : ℂ) (δ : I → ℂ) (bs : List I)
    (hj : j ∉ bs) (r : Bool) (w : SpinAmplitudes (Option I)) :
    auxSlice r (swapSpin none (some j)
      (inhomogeneousSpinRow none η (Option.elim' 0 δ) (bs.map some) u w)) =
      inhomogeneousSpinRow j η δ bs u (auxSlice r (swapSpin none (some j) w)) := by
  induction bs generalizing w with
  | nil => rfl
  | cons k bs ih =>
    have kj : k ≠ j := fun h => hj (by simp [h])
    have jb : j ∉ bs := fun h => hj (List.mem_cons_of_mem k h)
    have sk : Equiv.swap (none : Option I) (some j) (some k) = some k :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using kj)
    simp only [List.map_cons, inhomogeneousSpinRow, Option.elim'_some, swap_localR, sk,
      Equiv.swap_apply_left, slice_localR, ih jb]

private theorem row_add (a : I) (η u : ℂ) (δ : I → ℂ) (bs : List I)
    (v w : SpinAmplitudes I) :
    inhomogeneousSpinRow a η δ bs u (fun x => v x+w x) =
      fun x => inhomogeneousSpinRow a η δ bs u v x + inhomogeneousSpinRow a η δ bs u w x := by
  have h (b : I) (t : ℂ) (v w : SpinAmplitudes I) :
      localR a b η t (fun x => v x+w x) = fun x => localR a b η t v x+localR a b η t w x := by
    funext x
    by_cases e : x a=x b <;> simp [localR,swapSpin,e] <;> ring
  induction bs generalizing v w with
  | nil => rfl
  | cons b bs ih => simp only [inhomogeneousSpinRow,h,ih]

private theorem row_zero (a : I) (η u : ℂ) (δ : I → ℂ) (bs : List I) :
    inhomogeneousSpinRow a η δ bs u (fun _ => 0) = fun _ => 0 := by
  simpa using row_scale a η u δ bs 0 (fun _ => 0)

omit [DecidableEq I] in
private theorem addAux_eta (x : Option I → Bool) : addAux (x none) (x ∘ some) = x := by
  funext i
  cases i <;> rfl

omit [DecidableEq I] in
private theorem slice_auxKet (r s : Bool) (w : SpinAmplitudes I) :
    auxSlice r (auxKet s w) = if r=s then w else fun _ => 0 := by
  by_cases e : r=s
  · rw [ite_eq_left e]
    funext x
    simp [auxSlice, auxKet, addAux, e, Function.comp_def]
  · rw [ite_eq_right e]
    funext x
    simp [auxSlice, auxKet, addAux, e]

private theorem move_row_across_swap (j : I) (η u : ℂ) (δ : I → ℂ) (bs : List I)
    (hj : j ∉ bs) (r : Bool) (w : SpinAmplitudes I) :
    inhomogeneousSpinRow none η (Option.elim' 0 δ) (bs.map some) u
      (swapSpin none (some j) (auxKet r w)) =
      swapSpin none (some j) (auxKet r (inhomogeneousSpinRow j η δ bs u w)) := by
  have e : swapSpin none (some j)
      (inhomogeneousSpinRow none η (Option.elim' 0 δ) (bs.map some) u
        (swapSpin none (some j) (auxKet r w))) =
        auxKet r (inhomogeneousSpinRow j η δ bs u w) := by
    funext x
    have g := slice_swap_row j η u δ bs hj (x none) (swapSpin none (some j) (auxKet r w))
    rw [swapSpin_twice, slice_auxKet] at g
    have term := congrFun g (x ∘ some)
    simp only [auxSlice, addAux_eta, auxKet] at term ⊢
    by_cases h : x none=r <;> simpa [h, row_zero] using term
  rw [← e,swapSpin_twice]

private theorem localR_swap_commute (a b : I) (η u : ℂ) (w : SpinAmplitudes I) :
    localR a b η u (swapSpin a b w) = swapSpin a b (localR a b η u w) := by
  funext x
  by_cases e : x a = x b
  · simp [localR,swapSpin,Function.comp_def,e]
  · simp [localR,swapSpin,Function.comp_def,e, Ne.symm e]

private theorem slice_swap_weight (j : I) (η u : ℂ) (r : Bool) (w : SpinAmplitudes I)
    (x : I → Bool) :
    auxSlice r (swapSpin none (some j) (localR none (some j) η u (auxKet r w))) x =
      (if r=x j then sinh (u+η)/sinh η else 1)*w x := by
  let y := addAux r x
  have yn : y none=r := rfl
  have yj : y (some j)=x j := rfl
  change localR none (some j) η u (auxKet r w) (y ∘ Equiv.swap none (some j)) = _
  by_cases e : r=x j
  · have ss : y ∘ Equiv.swap none (some j) = y :=
      funext (Equiv.apply_swap_eq_self (yn ▸ yj ▸ e : y none=y (some j)))
    rw [ss]
    simp only [localR, yn, yj, auxKet, ite_true, e]
    rfl
  · have ss : (y ∘ Equiv.swap none (some j)) ∘ Equiv.swap none (some j) = y :=
      funext fun t => congrArg y (Equiv.swap_apply_self none (some j) t)
    simp [localR,auxKet,swapSpin,Function.comp_apply,ss,yn,yj,e,Ne.symm e,
      show y ∘ some=x from rfl]

private theorem traced_swap_weight (j : I) (η u : ℂ) (w : SpinAmplitudes I)
    (x : I → Bool) :
    (auxSlice false (swapSpin none (some j) (localR none (some j) η u (auxKet false w))) x +
     auxSlice true (swapSpin none (some j) (localR none (some j) η u (auxKet true w))) x) =
      (1+sinh (u+η)/sinh η)*w x := by
  rw [slice_swap_weight,slice_swap_weight]
  cases x j <;> simp <;> ring

/-- The trace over the auxiliary spin of the actual nonuniform six-vertex
double row, acting on the full physical space indexed by spin configurations. -/
def tracedInhomogeneousRow (η u : ℂ) (δ : I → ℂ) (bs : List I) (w : SpinAmplitudes I) :=
  partialTrace (inhomogeneousSpinRow none η (Option.elim' 0 δ) (bs.map some) u) w

theorem tracedInhomogeneousRow_outer_positive (j : I) {η : ℂ} (hη : sinh η≠0)
    (δ : I → ℂ) (bs : List I) (hj : j ∉ bs) (w : SpinAmplitudes I) :
    tracedInhomogeneousRow η (δ j) δ (j::bs) w = fun x =>
      (1+sinh (2*δ j+η)/sinh η)*inhomogeneousSpinRow j η δ bs (δ j) w x := by
  funext x
  simp only [tracedInhomogeneousRow, partialTrace, List.map_cons, inhomogeneousSpinRow,
    Option.elim'_some, sub_self, localR_regular _ _ hη, ← two_mul]
  let incoming := fun r => localR none (some j) η (2*δ j) (auxKet r w)
  have g (r : Bool) := congrFun (slice_swap_row j η (δ j) δ bs hj r (incoming r)) x
  change (auxSlice false (swapSpin none (some j) (inhomogeneousSpinRow none η (Option.elim' 0 δ)
    (bs.map some) (δ j) (incoming false))) x +
    auxSlice true (swapSpin none (some j) (inhomogeneousSpinRow none η (Option.elim' 0 δ)
    (bs.map some) (δ j) (incoming true))) x) = _
  rw [g false,g true]
  dsimp only [incoming]
  rw [←congrFun (row_add j η (δ j) δ bs _ _) x]
  simp_rw [traced_swap_weight]
  rw [row_scale]

theorem tracedInhomogeneousRow_outer_negative (j : I) {η : ℂ} (hη : sinh η≠0)
    (δ : I → ℂ) (bs : List I) (hj : j ∉ bs) (w : SpinAmplitudes I) :
    tracedInhomogeneousRow η (-(δ j)) δ (j::bs) w = fun x =>
      (1+sinh (-(2*δ j)+η)/sinh η)*inhomogeneousSpinRow j η δ bs (-(δ j)) w x := by
  funext x
  simp only [tracedInhomogeneousRow, partialTrace, List.map_cons, inhomogeneousSpinRow,
    Option.elim'_some, neg_add_cancel, localR_regular _ _ hη,
    move_row_across_swap j η (-(δ j)) δ bs hj,localR_swap_commute]
  rw [show -δ j-δ j = -(2*δ j) by ring]
  exact traced_swap_weight j η _ _ x

def exteriorSiteScalar (η d : ℂ) (δ : I → ℂ) (bs : List I) : ℂ :=
  (1+sinh (-(2*d)+η)/sinh η)*(1+sinh (2*d+η)/sinh η)*doubleRowFactor η d δ bs

/-- Physical inversion identity at the outermost inhomogeneity of an arbitrary
finite open chain. The second application is taken at the opposite parameter. -/
theorem tracedInhomogeneousRow_outer_inversion (j : I) {η : ℂ} (hη : sinh η≠0)
    (δ : I → ℂ) (bs : List I) (hj : j ∉ bs) (w : SpinAmplitudes I) :
    tracedInhomogeneousRow η (-(δ j)) δ (j::bs)
      (tracedInhomogeneousRow η (δ j) δ (j::bs) w) =
      fun x => exteriorSiteScalar η (δ j) δ bs*w x := by
  rw [tracedInhomogeneousRow_outer_positive j hη δ bs hj,
    tracedInhomogeneousRow_outer_negative j hη δ bs hj, row_scale,
    inhomogeneousSpinRow_inverse j hη]
  funext x
  simp only [exteriorSiteScalar]
  ring

end Inversion
section ScalarInversion
open Polynomial

private theorem site_factor_pair (η u x : ℂ) (hη : sinh η≠0) :
    (sinh ((-u+η)+x)*sinh ((-u+η)-x)/sinh η^2) *
      (sinh ((u+η)+x)*sinh ((u+η)-x)/sinh η^2) =
      siteUnitarityFactor η (u+x)*siteUnitarityFactor η (u-x) := by
  have h (z : ℂ) : sinh (η-z)*sinh (η+z) = sinh η^2 - sinh z^2 := by
    have a := XXZ.BetheFusion.weight_identity z η
    rw [show η-z= -(z-η) by ring, sinh_neg, add_comm η z]
    linear_combination a
  rw [show (-u+η)+x=η-(u-x) by ring,show (-u+η)-x=η-(u+x) by ring,
    show (u+η)+x=η+(u+x) by ring,show (u+η)-x=η+(u-x) by ring]
  calc
    _ = ((sinh (η-(u+x))*sinh (η+(u+x))) * (sinh (η-(u-x))*sinh (η+(u-x)))) /
      (sinh η^2)^2 := by ring
    _ = _ := by rw [h,h]; unfold siteUnitarityFactor; field_simp [hη]

private theorem candidate_first_term {L m : ℕ} (η u : ℂ) (δ : Fin L → ℂ) (A : Fin m → ℂ)
    (j : Fin L) (hj : u=δ j ∨ u= -δ j) :
    siteTransferEigenvalue L η A (∏ l, (X-C (cosh (2*δ l)))) u =
      (1+sinh η/sinh (2*u+η)) *
       (∏ l, (sinh ((u+η)+δ l)*sinh ((u+η)-δ l)/sinh η^2)) *
       ∏ i, transferRootFirst (A i) η u := by
  rw [siteTransferEigenvalue, transferSiteFactor_product, transferSiteFactor_product]
  have f : (∏ l, (sinh (u+δ l)*sinh (u-δ l)/sinh η^2))=0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rcases hj with hj|hj <;> rw [hj] <;> simp
  rw [f,zero_mul,add_zero]

private theorem root_opposite (η u A : ℂ)
    (n₁ : sinh (A-u)≠0) (n₂ : sinh (A+u)≠0)
    (n₃ : sinh ((A+η)-u)≠0) (n₄ : sinh ((A+η)+u)≠0) :
    transferRootFirst A η (-u) * transferRootFirst A η u = 1 := by
  simp only [transferRootFirst, sub_neg_eq_add, ← sub_eq_add_neg]
  field_simp [n₁,n₂,n₃,n₄]

private theorem scalar_head {η u : ℂ} (hη : sinh η ≠ 0)
    (p : sinh (2*u+η) ≠ 0) (n : sinh (2*(-u)+η) ≠ 0) :
    (1+sinh η/sinh (2*(-u)+η)) * (1+sinh η/sinh (2*u+η)) *
      (siteUnitarityFactor η (u+u) * siteUnitarityFactor η (u-u)) =
      (1+sinh (-(2*u)+η)/sinh η) * (1+sinh (2*u+η)/sinh η) := by
  have bp : sinh (-(2*u)+η) ≠ 0 := by simpa only [mul_neg] using n
  have ww : sinh (-(2*u)+η)*sinh (2*u+η) = sinh η^2-sinh (2*u)^2 := by
    rw [show -(2*u)+η = -(2*u-η) by ring, sinh_neg]
    linear_combination XXZ.BetheFusion.weight_identity (2*u) η
  have ratio : siteUnitarityFactor η (u+u) =
      sinh (-(2*u)+η)*sinh (2*u+η)/sinh η^2 := by
    rw [← two_mul, siteUnitarityFactor, ww]
    field_simp [hη]
  rw [mul_neg, sub_self, show siteUnitarityFactor η 0 = 1 by simp [siteUnitarityFactor],
    mul_one, ratio]
  field_simp [hη,bp,p]
  ring

private theorem scalar_tail {L : ℕ} (η u : ℂ) (d : Fin L → ℂ) :
    (∏ i, siteUnitarityFactor η (u+d i)*siteUnitarityFactor η (u-d i)) =
    doubleRowFactor η u d (List.ofFn id) := by
  simp only [doubleRowFactor, List.map_ofFn, List.prod_ofFn, Function.comp_apply, id_eq]
  exact Finset.prod_congr rfl fun _ _ => mul_comm _ _

set_option maxHeartbeats 400000 in
/-- At a pair of opposite physical site parameters the candidate scalar
has the same inversion product. No Bethe equations or norm formula occur. -/
theorem siteTransferEigenvalue_outer_inversion {L m : ℕ} {η : ℂ} (hη : sinh η≠0)
    (δ : Fin (L+1) → ℂ) (A : Fin m → ℂ)
    (p : sinh (2*δ 0+η)≠0) (n : sinh (2*(-δ 0)+η)≠0)
    (reg : ∀ i, sinh (A i-δ 0)≠0 ∧ sinh (A i+δ 0)≠0 ∧
        sinh ((A i+η)-δ 0)≠0 ∧ sinh ((A i+η)+δ 0)≠0) :
    let P := ∏ l, (X-C (cosh (2*δ l)))
    siteTransferEigenvalue (L+1) η A P (-δ 0) * siteTransferEigenvalue (L+1) η A P (δ 0) =
      exteriorSiteScalar η (δ 0) (fun i : Fin L => δ i.succ) (List.ofFn id) := by
  dsimp only
  rw [candidate_first_term η (-δ 0) δ A 0 (Or.inr rfl),candidate_first_term η (δ 0) δ A 0 (Or.inl rfl)]
  let b := fun u => 1+sinh η/sinh (2*u+η)
  let s := fun u j => sinh ((u+η)+δ j)*sinh ((u+η)-δ j)/sinh η^2
  let r := fun u i => transferRootFirst (A i) η u
  change (b (-δ 0) * ∏ j, s (-δ 0) j) * (∏ i, r (-δ 0) i) *
    ((b (δ 0) * ∏ j, s (δ 0) j) * ∏ i, r (δ 0) i) = _
  have rr : (∏ i, r (-δ 0) i * r (δ 0) i)=1 := by
    apply Finset.prod_eq_one
    intro i _
    obtain ⟨a,b',c,d⟩ := reg i
    exact root_opposite η (δ 0) (A i) a b' c d
  have kk : ∀ j, s (-δ 0) j * s (δ 0) j =
      siteUnitarityFactor η (δ 0+δ j)*siteUnitarityFactor η (δ 0-δ j) :=
    fun j => site_factor_pair η (δ 0) (δ j) hη
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, rr, mul_one, mul_mul_mul_comm,
    ← Finset.prod_mul_distrib]
  simp_rw [kk]
  rw [Fin.prod_univ_succ, ← mul_assoc, scalar_head hη p n, scalar_tail]
  rfl

end ScalarInversion
section Trace
variable {I : Type*} [DecidableEq I]

private theorem localR_phys_auxKet (j k : I) (η u : ℂ) (r : Bool) (w : SpinAmplitudes I) :
    localR (some j) (some k) η u (auxKet r w) = auxKet r (localR j k η u w) := by
  funext x
  have h := congrFun (slice_localR (x none) j k η u (auxKet r w)) (x ∘ some)
  rw [slice_auxKet] at h
  simp only [auxSlice,addAux_eta] at h
  rw [h]
  by_cases e : x none=r
  · simp [auxKet,e]
  · simp [auxKet,e,localR,swapSpin]

theorem tracedInhomogeneousRow_intertwiner {j k : I} {η v u : ℂ} (δ : I → ℂ)
    (l s : List I)
    (h : ∀ w, inhomogeneousSpinRow none η (Option.elim' 0 δ) (l.map some) u
        (localR (some j) (some k) η v w) =
          localR (some j) (some k) η v
            (inhomogeneousSpinRow none η (Option.elim' 0 δ) (s.map some) u w))
    (w : SpinAmplitudes I) :
    tracedInhomogeneousRow η u δ l (localR j k η v w) =
      localR j k η v (tracedInhomogeneousRow η u δ s w) := by
  funext x
  let op := fun (ls : List I) => inhomogeneousSpinRow none η (Option.elim' 0 δ) (ls.map some) u
  let term := fun r => auxSlice r (op s (auxKet r w))
  have each (r : Bool) : auxSlice r (op l (auxKet r (localR j k η v w))) =
      localR j k η v (term r) := by
    rw [←localR_phys_auxKet]
    exact (congrArg (auxSlice r) (h (auxKet r w))).trans (slice_localR r j k η v _)
  change auxSlice false (op l (auxKet false (localR j k η v w))) x +
    auxSlice true (op l (auxKet true (localR j k η v w))) x = _
  rw [congrFun (each false) x,congrFun (each true) x]
  change localR j k η v (term false) x + localR j k η v (term true) x =
    localR j k η v (fun z => term false z + term true z) x
  by_cases e : x j = x k <;> simp [localR,swapSpin,e] <;> ring

end Trace
end XXZ.Bethe
