import XXZ.PhaseThreeOrbitRoots
import XXZ.FcEtale
import XXZ.PhaseThreeAuxRows
import Mathlib.Data.Finset.Sort
import XXZ.PhaseThreeOrbitDerivative
section
-- PhaseThreeGenericSquare

/-! Step 61, count §5.3. Adapt the private arguments from this
project's FcEtaleJacobian and FcGeneric to a square polynomial map.
The map need not be finite, dominant or have positive generic degree. -/
noncomputable section
namespace XXZ.Step61.RegularMap
open Step37.WeightedMap

section
open Polynomial

/-- A nonzero value of D at x would let us differentiate an algebraic
relation for x repeatedly, ending with a nonzero constant relation. -/
private theorem derivation_zero {S A : Type*} [CommRing S] [IsDomain S] [CharZero S]
    [CommRing A] [IsDomain A] [Algebra S A] [FaithfulSMul S A]
    (D : Derivation S A A) (x : A) (hx : IsAlgebraic S x) : D x = 0 := by
  obtain ⟨p,hp,he⟩ := hx
  by_contra hne
  have ha (m : ℕ) (q : S[X]) (hq : q.natDegree = m) (hq0 : q ≠ 0)
      (heq : aeval x q = 0) : False := by
    induction m using Nat.strong_induction_on generalizing q with
    | ind m ih =>
      by_cases hm : q.natDegree = 0
      · have hc := eq_C_of_natDegree_eq_zero hm
        rw [hc, aeval_C] at heq
        have hz := (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective S A)).mp heq
        exact hq0 (hc.trans (by rw [hz, map_zero]))
      have hd := D.map_aeval q x
      rw [heq, map_zero, smul_eq_mul] at hd
      exact ih _ ((natDegree_derivative_lt hm).trans_eq hq) q.derivative rfl
        (derivative_ne_zero.mpr hm) ((mul_eq_zero.mp hd.symm).resolve_right hne)
  exact ha _ p rfl hp he

end

/-- A derivation killing the generators of a generically algebraic extension of
subalgebras vanishes on the entire extension in characteristic zero. -/
private theorem kills_generators {B ι : Type*} [CommRing B] [IsDomain B] [Algebra ℂ B]
    [CharZero B] (g : ι → B) (ind : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range g)) B)
    (D : Derivation ℂ B B) (hg : ∀ i, D (g i) = 0) (x : B) : D x = 0 := by
  let S := Algebra.adjoin ℂ (Set.range g)
  have he : Set.EqOn D (0 : Derivation ℂ B B) (Set.range g) := by
    rintro _ ⟨i,rfl⟩
    exact hg i
  have hs (s : S) : D (algebraMap S B s) = 0 := Derivation.eqOn_adjoin he s.property
  let E : Derivation S B B := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro s a
      change D (s • a) = s • D a
      rw [Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hs,
        smul_zero, add_zero, smul_eq_mul]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  exact derivation_zero E x (ind.isAlgebraic x)

open MvPolynomial
variable {σ : Type} [Fintype σ] (f : σ → MvPolynomial σ ℂ)
local notation "A" => MvPolynomial σ ℂ

theorem algebraic (hi : AlgebraicIndependent ℂ f) :
    Algebra.IsAlgebraic (ring f) (A) :=
  (hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [MvPolynomial.trdeg_of_isDomain])).isAlgebraic

theorem critical_ne [DecidableEq σ] (hi : AlgebraicIndependent ℂ f) :
    (jacobian f).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hD (i : σ) : direction v (f i) = 0 := by
    rw [direction_apply]
    exact congrFun he i
  apply hv
  funext i
  rw [← direction_X v i]
  exact kills_generators f (algebraic f hi) (direction v) hD (X i)

theorem avoid_independent (hi : AlgebraicIndependent ℂ f) {p : A} (hp : p ≠ 0) :
    ∃ b : A, b ≠ 0 ∧ ∀ (y x : σ → ℂ), eval y b ≠ 0 →
      (∀ i, eval x (f i) = y i) → eval x p ≠ 0 := by
  obtain ⟨s,hs,hdiv⟩ := ((algebraic f hi).isAlgebraic p).exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero hp)
  refine ⟨hi.aevalEquiv.symm s,(map_ne_zero_iff _ hi.aevalEquiv.symm.injective).mpr hs,?_⟩
  intro y x hb hx h
  have he : (aeval (R := ℂ) x).comp (aeval f) = aeval y := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, aeval_eq_eval,hx]
  have h' := map_dvd (aeval (R := ℂ) x) hdiv
  rw [aeval_eq_eval, h, zero_dvd_iff] at h'
  apply hb
  rw [← aeval_eq_eval, ← he, AlgHom.comp_apply, ← hi.algebraMap_aevalEquiv,
    AlgEquiv.apply_symm_apply, aeval_eq_eval]
  exact h'

end XXZ.Step61.RegularMap
end
end
section
-- PhaseThreeGenericFinite

/-! A polynomial relation over the target for each coordinate.
Only a finite upper bound is needed, not an extension theorem. -/
noncomputable section
open MvPolynomial
namespace XXZ.Step61.RegularMap
open Step37.WeightedMap
variable {σ : Type} [Fintype σ] (f : σ → MvPolynomial σ ℂ)
local notation "A" => MvPolynomial σ ℂ

def Input (y : σ → ℂ) := { x : σ → ℂ // ∀ i, eval x (f i) = y i }

-- Adapted from the project lemma eval_over in FcGenericUpper.
theorem eval_over (hi : AlgebraicIndependent ℂ f) {x y : σ → ℂ}
    (h : ∀ i, eval x (f i) = y i) :
    (value f hi y).toRingHom = (eval x).comp (algebraMap (ring f) (A)) := by
  ext s
  have he : (aeval (R := ℂ) x).comp (aeval f) = aeval y := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, aeval_eq_eval, h]
  change aeval y (hi.aevalEquiv.symm s) = eval x (algebraMap (ring f) (A) s)
  rw [← he, AlgHom.comp_apply, ← hi.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply,
    aeval_eq_eval]

theorem root_coordinate (hi : AlgebraicIndependent ℂ f) (i : σ) :
    ∃ b : A, b ≠ 0 ∧ ∀ y : σ → ℂ, eval y b ≠ 0 →
      ∃ v : Finset ℂ, ∀ x : Input f y, x.val i ∈ v := by
  classical
  obtain ⟨p,hp,h⟩ := (algebraic f hi).isAlgebraic (X i)
  let c := p.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  refine ⟨hi.aevalEquiv.symm c,(map_ne_zero_iff _ hi.aevalEquiv.symm.injective).mpr hc,?_⟩
  intro y hy
  let q := p.map (value f hi y).toRingHom
  have hn : q ≠ 0 := by
    intro h0
    have ha : q.coeff p.natDegree = value f hi y c := Polynomial.coeff_map _ _
    rw [h0,Polynomial.coeff_zero] at ha
    apply hy
    rw [←aeval_eq_eval]
    exact ha.symm
  refine ⟨q.roots.toFinset, fun x => Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hn).mpr ?_)⟩
  change Polynomial.eval (x.val i) (p.map _) = 0
  rw [Polynomial.eval_map, eval_over f hi x.property]
  have he := congrArg (eval x.val) h
  rw [map_zero,Polynomial.aeval_def, Polynomial.hom_eval₂,eval_X] at he
  exact he

theorem finite_generic (hi : AlgebraicIndependent ℂ f) :
    ∃ b : A, b ≠ 0 ∧ ∀ y : σ → ℂ, eval y b ≠ 0 → Finite (Input f y) := by
  classical
  choose b hb h using root_coordinate f hi
  refine ⟨∏ i, b i, Finset.prod_ne_zero_iff.mpr fun i _ => hb i,?_⟩
  intro y hy
  rw [map_prod, Finset.prod_ne_zero_iff] at hy
  choose v hv using fun i => h i y (hy i (Finset.mem_univ i))
  let u (x : Input f y) (i : σ) : ↥(v i) := ⟨_,hv i x⟩
  apply Finite.of_injective u
  intro a b h
  exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

end XXZ.Step61.RegularMap

end
end
section
-- PhaseThreeGenericOpen

/-! Step 61, count §5.3. A non-dominant map is allowed and then the
generic fibre is empty. No global finiteness is imposed on the map. -/
noncomputable section
open MvPolynomial
namespace XXZ.Step61.RegularMap
open Step37.WeightedMap
variable {σ : Type} [Fintype σ] (f : σ → MvPolynomial σ ℂ)
local notation "A" => MvPolynomial σ ℂ

theorem general (p : A) (hp : p ≠ 0) :
    ∃ b : A, b ≠ 0 ∧ ∀ y : σ → ℂ, eval y b ≠ 0 →
      Finite (Input f y) ∧ ∀ x : Input f y, eval x.val p ≠ 0 ∧
        Function.Bijective (fderiv ℂ (fun z i => eval z (f i)) x.val) := by
  classical
  by_cases hi : AlgebraicIndependent ℂ f
  · obtain ⟨b,hb,h⟩ := finite_generic f hi
    obtain ⟨c,hc,h'⟩ := avoid_independent f hi (mul_ne_zero hp (critical_ne f hi))
    refine ⟨b*c,mul_ne_zero hb hc,?_⟩
    intro y hy
    rw [map_mul, mul_ne_zero_iff] at hy
    refine ⟨h y hy.1,?_⟩
    intro x
    have h0 := h' y x.val hy.2 x.property
    rw [map_mul,mul_ne_zero_iff,jacobian_det_eval] at h0
    exact ⟨h0.1,bijective_fderiv_of_det f x.val h0.2⟩
  rw [algebraicIndependent_iff] at hi
  push Not at hi
  obtain ⟨b,hb,hb'⟩ := hi
  refine ⟨b,hb',fun y hy => ?_⟩
  haveI : IsEmpty (Input f y) := by
    constructor
    intro x
    have he : (aeval (R := ℂ) x.val).comp (aeval f) = aeval y := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, aeval_X, aeval_eq_eval,x.property]
    apply hy
    rw [←aeval_eq_eval,←he,AlgHom.comp_apply,hb,map_zero]
  exact ⟨inferInstance,fun x => isEmptyElim x⟩

end XXZ.Step61.RegularMap

end
end
section
-- PhaseThreeLimitCoordinates

/-! Read f from the first 2k coordinates and C in increasing order.
All row and centre equations can be required to have regular values
at once, independently of the missing branch identification. -/
noncomputable section
open MvPolynomial Finset
namespace XXZ.Step61.Limit
open Auxiliary
variable {n s k r : ℕ}

abbrev Id (n : ℕ) := Fin (2*n)
abbrev Point (n : ℕ) := Id n → ℂ
abbrev Polys (n : ℕ) := MvPolynomial (Id n) ℂ
abbrev Eqns (n : ℕ) := Id n → Polys n
abbrev Solutions (F : Eqns n) (y : Point n) := RegularMap.Input F y

def segment (n k r : ℕ) (x : Point n) (i : Var k r) : ℂ :=
  if h : eqIndex i < 2*n then x ⟨eqIndex i,h⟩ else 0

def order (hk : k ≤ n) (hr : r ≤ k) (i : Var k r) : Id n :=
  ⟨eqIndex i, (finSumFinEquiv i).isLt.trans_le (by omega)⟩

theorem order_injective (hk : k ≤ n) (hr : r ≤ k) :
    Function.Injective (order hk hr) := by
  intro i j he
  have h : eqIndex i = eqIndex j := congrArg (@Fin.val (2*n)) he
  exact finSumFinEquiv.injective (Fin.ext h)

theorem segment_good (hk : k ≤ n) (hr : r ≤ k) {p : Auxiliary.Polys k r}
    (hp : p ≠ 0) :
    ∃ q : Polys n, q ≠ 0 ∧ ∀ x : Point n,
      eval x q ≠ 0 → eval (segment n k r x) p ≠ 0 := by
  refine ⟨rename (order hk hr) p,(map_ne_zero_iff _
    (rename_injective _ (order_injective hk hr))).mpr hp,?_⟩
  intro x h
  rw [eval_rename] at h
  have he : segment n k r x = x ∘ order hk hr := by
    funext i
    rw [segment,dif_pos (show eqIndex i < 2*n from (order hk hr i).isLt)]
    rfl
  rw [he];exact h

theorem all_principal {ι : Type} [Fintype ι] (p : ι → Point n → Prop)
    (h : ∀ i, ∃ b : Polys n, b ≠ 0 ∧ ∀ x : Point n, eval x b ≠ 0 → p i x) :
    ∃ b : Polys n, b ≠ 0 ∧ ∀ x : Point n, eval x b ≠ 0 → ∀ i, p i x := by
  classical
  choose b hb hp using h
  refine ⟨∏ i, b i,prod_ne_zero_iff.mpr (fun i _ => hb i),?_⟩
  intro x he i
  rw [map_prod,prod_ne_zero_iff] at he
  exact hp i x (he i (mem_univ i))

end XXZ.Step61.Limit

end
end
section
-- PhaseThreeLimitSimple

/-! Impose the centre restrictions simultaneously at all points
of every limiting fibre. -/
noncomputable section
open MvPolynomial Finset
namespace XXZ.Step61.Limit
open Auxiliary
variable {n s k r : ℕ}

def RegularAt (F : Eqns n) (k : ℕ) (y : Point n) : Prop :=
  Finite (Solutions F y) ∧ ∀ x : Solutions F y,
    Function.Bijective (fderiv ℂ (fun z i => eval z (F i)) x.val) ∧
    ∀ r ≤ k, eval (segment n k r x.val) (badCenter k r) ≠ 0

theorem centers (hk : k ≤ n) (F : Eqns n) :
    ∃ b : Polys n, b ≠ 0 ∧ ∀ y : Point n, eval y b ≠ 0 → RegularAt F k y := by
  obtain ⟨p,hp,h⟩ := all_principal
    (fun (r : Fin (k+1)) (x : Point n) =>
      eval (segment n k r.val x) (badCenter k r.val) ≠ 0)
    (fun r => segment_good hk (Nat.le_of_lt_succ r.isLt)
      (center_restriction (Nat.le_of_lt_succ r.isLt)).1)
  obtain ⟨b,hb,h'⟩ := RegularMap.general F p hp
  refine ⟨b,hb,fun y hy => ⟨(h' y hy).1,fun x => ?_⟩⟩
  obtain ⟨he,hj⟩ := (h' y hy).2 x
  exact ⟨hj,fun r hr => h x.val he ⟨r,by omega⟩⟩

def Good (s : ℕ) (z : ℕ → ℂ) (F : ℕ → Eqns n) (y : Point n) : Prop :=
  (∀ r ≤ n/s, eval (segment n n (r*s) y) (badSite (z r) n (r*s)) ≠ 0) ∧
  ∀ k ≤ n/s, RegularAt (F k) k y

theorem good_generic (hs : 0 < s) (z : ℕ → ℂ)
    (hz : ∀ r ≤ n/s, Off (z r)) (F : ℕ → Eqns n) :
    ∃ b : Polys n, b ≠ 0 ∧ ∀ y : Point n, eval y b ≠ 0 → Good s z F y := by
  obtain ⟨p,hp,h⟩ := all_principal
    (fun (r : Fin (n/s+1)) (x : Point n) =>
      eval (segment n n (r.val*s) x) (badSite (z r.val) n (r.val*s)) ≠ 0)
    (fun r => segment_good le_rfl
      ((Nat.le_div_iff_mul_le hs).mp (Nat.le_of_lt_succ r.isLt))
      (site_restriction (hz r.val (Nat.le_of_lt_succ r.isLt))
        ((Nat.le_div_iff_mul_le hs).mp (Nat.le_of_lt_succ r.isLt))).1)
  obtain ⟨q,hq,h'⟩ := all_principal
    (fun (k : Fin (n/s+1)) (x : Point n) => RegularAt (F k.val) k.val x)
    (fun k => centers ((Nat.le_of_lt_succ k.isLt).trans (Nat.div_le_self n s)) (F k.val))
  refine ⟨p*q,mul_ne_zero hp hq,?_⟩
  intro y hy
  rw [map_mul,mul_ne_zero_iff] at hy
  exact ⟨fun r hr => h y hy.1 ⟨r,by omega⟩,fun k hk => h' y hy.2 ⟨k,by omega⟩⟩

end XXZ.Step61.Limit

end
end
section
-- PhaseThreeLimitRows

/-! The only further requirement at a good target is to identify
the branches near the root of unity. In particular there are no
numerical assumptions about the sizes of either auxiliary fibre. -/
noncomputable section
open MvPolynomial Finset
namespace XXZ.Step61.Limit
open Auxiliary
variable {n s k r : ℕ}

open PhaseThreeCount

def Branches (s : ℕ) (z : ℕ → ℂ) (F : ℕ → Eqns n) (y : Point n) : Prop :=
  ∀ r, r ≤ n/s → Nonempty (
    (Σ k : Fin (n/s+1), Σ a : Solutions (F k.val) y,
      localFibre k.val r (segment n k.val r a.val)) ≃
        Fibre (atSite (z r) n (r*s)) (segment n n (r*s) y))

def counts (F : ℕ → Eqns n) (y : Point n) (k : ℕ) := Nat.card (Solutions (F k) y)

theorem rows_at (hs : 0 < s) (z : ℕ → ℂ)
    (hz : ∀ r ≤ n/s, Off (z r)) (F : ℕ → Eqns n) (y : Point n)
    (hg : Good s z F y) (hb : Branches s z F y) :
    Rows n s (counts F y) := by
  classical
  intro r hr
  obtain ⟨e⟩ := ((site_restriction (hz r hr) ((Nat.le_div_iff_mul_le hs).mp hr)).2
    _ (hg.1 r hr)).1
  let : ∀ k : Fin (n/s+1), Fintype (Solutions (F k.val) y) := fun k =>
    letI := (hg.2 k.val (Nat.le_of_lt_succ k.isLt)).1
    Fintype.ofFinite _
  let : ∀ k : Fin (n/s+1), ∀ a : Solutions (F k.val) y,
      Fintype (localFibre k.val r (segment n k.val r a.val)) :=
    fun k a => localFintype (((hg.2 k.val (Nat.le_of_lt_succ k.isLt)).2 a).2 r)
  have ht := Fintype.card_congr ((hb r hr).some.trans e.symm)
  rw [Fintype.card_fin] at ht
  rw [extend_row, ← ht, Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.card_sigma]
  have hx (a : Solutions (F k.val) y) :=
    local_card (r:=r) (((hg.2 k.val (Nat.le_of_lt_succ k.isLt)).2 a).2 r)
  simp only [hx,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_comm,
    counts,Nat.card_eq_fintype_card]

theorem general_rows (hs : 0 < s) (z : ℕ → ℂ)
    (hz : ∀ r ≤ n/s, Off (z r)) (F : ℕ → Eqns n) :
    ∃ b : Polys n, b ≠ 0 ∧ ∀ y : Point n, eval y b ≠ 0 →
      Good s z F y ∧ (Branches s z F y → Rows n s (counts F y)) := by
  obtain ⟨b,hb,h⟩ := good_generic hs z hz F
  exact ⟨b,hb,fun y hy => ⟨h y hy,rows_at hs z hz F y (h y hy)⟩⟩

end XXZ.Step61.Limit

end
end
section
-- PhaseThreeLimitSlots

/-! The 2n inputs of (1), in the order f, R, H. The coefficients
removed from H are m, m+s, ..., m+(2k−1)s. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Limit
open Auxiliary Step60.Fusion
variable {n s k m r : ℕ}


def gaps (m s k : ℕ) := (range (2*k)).image (fun j => m+s*j)

def slots (n s k : ℕ) := range (2*n-(n-k*s)) \ gaps (n-k*s) s k

theorem slots_card (hs : 0 < s) (hk : k*s ≤ n) :
    2*k + (n-k*s) + (slots n s k).card = 2*n := by
  have hg : (gaps (n-k*s) s k).card = 2*k := by
    unfold gaps
    rw [card_image_of_injective,card_range]
    intro i j he
    exact Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel he)
  have hl : gaps (n-k*s) s k ⊆ range (2*n-(n-k*s)) := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have he := Nat.mul_lt_mul_of_pos_left (mem_range.mp ha) hs
    rw [show s*(2*k) = 2*(k*s) by ring] at he
    rw [mem_range]; omega
  have h := card_le_card hl
  rw [hg,card_range] at h
  rw [slots,card_sdiff_of_subset hl,card_range,hg]
  omega

def variableAt (n i : ℕ) : Polys n :=
  if h : i < 2*n then MvPolynomial.X ⟨i,h⟩ else 0

def monicVar (n b a i : ℕ) : Polys n :=
  if i < a then variableAt n (b+i) else if i = a then 1 else 0

def hVar (n s k i : ℕ) : Polys n :=
  if h : i ∈ slots n s k then
    let j := ((slots n s k).orderIsoOfFin rfl).symm ⟨i,h⟩
    variableAt n (2*k + (n-k*s) + j.val)
  else 0

def monicValue (b a : ℕ) (x : Point n) := pack a (fun i => MvPolynomial.eval x (monicVar n b a i))
def hValue (s k : ℕ) (x : Point n) :=
  pack (2*n-(n-k*s)) (fun i => MvPolynomial.eval x (hVar n s k i))

theorem monic_coeff (b a i : ℕ) (x : Point n) :
    (monicValue b a x).coeff i = MvPolynomial.eval x (monicVar n b a i) :=
  coeff_pack _ _ (fun j h => by simp [monicVar,not_lt.mpr h.le,h.ne']) _

theorem monic_deg (b a : ℕ) (x : Point n) :
    (monicValue b a x).Monic ∧ (monicValue b a x).natDegree = a := by
  have hc : (monicValue b a x).coeff a = 1 := by simp [monic_coeff,monicVar]
  have hn : (monicValue b a x).natDegree = a := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_)
      (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
    intro j hj
    simp [monic_coeff,monicVar,not_lt.mpr hj.le,hj.ne']
  exact ⟨by rw [Monic,leadingCoeff,hn,hc],hn⟩

theorem h_coeff (s k i : ℕ) (x : Point n) :
    (hValue s k x).coeff i = MvPolynomial.eval x (hVar n s k i) := by
  apply coeff_pack
  intro j hj
  have h : j ∉ slots n s k := fun hg =>
    (mem_range.mp (mem_sdiff.mp hg).1).not_ge hj.le
  simp [hVar,h]

theorem h_gap (s k j : ℕ) (x : Point n) (hj : j < 2*k) :
    (hValue s k x).coeff (n-k*s+s*j) = 0 := by
  have hi : n-k*s+s*j ∉ slots n s k :=
    fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩)
  simp [h_coeff,hVar,hi]

theorem h_high (s k i : ℕ) (x : Point n) (hi : 2*n-(n-k*s) ≤ i) :
    (hValue s k x).coeff i = 0 := by
  have hx : i ∉ slots n s k := fun h => (mem_range.mp (mem_sdiff.mp h).1).not_ge hi
  simp [h_coeff,hVar,hx]

end XXZ.Step61.Limit

end
end
section
-- PhaseThreeLimitForms

/-! Write the coefficient map in §1 as actual polynomials in its
2n inputs. Keep the entire polynomial on the right for comparison. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Limit
open Auxiliary Step60.Fusion
variable {n s k m r : ℕ}


def prodForm (z : ℂ) (m : ℕ) (R : ℂ[X]) :=
  ∑ i ∈ range (m+1), ∑ j ∈ range (m+1), C (R.coeff i * R.coeff j) * prodK z i j

def diffForm (z : ℂ) (m d : ℕ) (H R : ℂ[X]) :=
  ∑ i ∈ range (d+1), ∑ j ∈ range (m+1), C (H.coeff i * R.coeff j) * diffK z i j

def equation (z : ℂ) (ℓ : ℂ[X]) (s k : ℕ) (x : Point n) :=
  let m := n-k*s
  let R := monicValue (2*k) m x
  prodForm z m R * (monicValue 0 (2*k) x).comp ℓ +
    diffForm z m (2*n-m) (hValue s k x) R

def coeffs (z : ℂ) (ℓ : ℂ[X]) (n s k : ℕ) : Eqns n := fun a =>
  let m := n-k*s
  let R := monicVar n (2*k) m
  (∑ i ∈ range (m+1), ∑ j ∈ range (m+1), ∑ l ∈ range (2*k+1),
    R i * R j * monicVar n 0 (2*k) l * MvPolynomial.C ((prodK z i j * ℓ^l).coeff a.val)) +
  ∑ i ∈ range (2*n-m+1), ∑ j ∈ range (m+1),
    hVar n s k i * R j * MvPolynomial.C ((diffK z i j).coeff a.val)

theorem prod_expand (z : ℂ) (ℓ : ℂ[X]) (m a : ℕ) (R : ℂ[X]) (x : Point n) :
    prodForm z m R * (monicValue 0 a x).comp ℓ =
    ∑ i ∈ range (m+1), ∑ j ∈ range (m+1), ∑ l ∈ range (a+1),
      C (R.coeff i*R.coeff j * MvPolynomial.eval x (monicVar n 0 a l)) *
        (prodK z i j * ℓ^l) := by
  simp only [prodForm,monicValue,pack,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,
    sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [map_mul]
  ring

theorem agrees (z : ℂ) (ℓ : ℂ[X]) (s k : ℕ) (x : Point n) (i : Id n) :
    (equation z ℓ s k x).coeff i.val =
      MvPolynomial.eval x (coeffs z ℓ n s k i) := by
  simp only [equation,prod_expand,diffForm,coeff_add,finsetSum_coeff,
    monic_coeff,h_coeff,coeffs,map_add,map_sum,map_mul,MvPolynomial.eval_C]
  simp only [←C_mul,coeff_C_mul]

theorem f_segment (x : Point n) (r k : ℕ) (i : Var k r) (hr : r ≤ k) :
    (monicValue 0 (2*k) x).coeff (eqIndex i) = segment n k r x i := by
  have hi : eqIndex i < 2*k := (finSumFinEquiv i).isLt.trans_le (by omega)
  rw [monic_coeff,monicVar,if_pos hi,zero_add,variableAt,segment]
  split <;> simp

end XXZ.Step61.Limit

end
end
section
-- PhaseThreeLimitDegree

/-! The two terms in (1): the first is monic, the second has
degree strictly below 2n, even if one of the index sets is empty. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Limit
open Auxiliary Step60.Fusion
variable {n s k m r : ℕ}


open Complex
theorem prod_degree (η : ℂ) {R : ℂ[X]} (hm : R.Monic) (hd : R.natDegree = m) :
    (prodForm (cosh η) m R).Monic ∧ (prodForm (cosh η) m R).natDegree = 2*m := by
  have hh : exp η * exp (-η) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  let p (i j : ℕ) := C (R.coeff i*R.coeff j)*prodK (cosh η) i j
  have h (i j : ℕ) : (p i j).natDegree ≤ i+j :=
    (natDegree_C_mul_le _ _).trans (prodK_head (two_cosh η) hh i j).1
  have hle : (prodForm (cosh η) m R).natDegree ≤ 2*m := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi =>
      natDegree_sum_le_of_forall_le _ _ fun j hj => (h i j).trans ?_
    rw [mem_range] at hi hj; omega
  have hc : (prodForm (cosh η) m R).coeff (2*m) = 1 := by
    unfold prodForm
    rw [finsetSum_coeff,sum_eq_single_of_mem m (mem_range.mpr (by omega))]
    · rw [finsetSum_coeff,sum_eq_single_of_mem m (mem_range.mpr (by omega))]
      · have ht := (prodK_head (two_cosh η) hh m m).2
        have hr : R.coeff m = 1 := hd ▸ hm
        rw [coeff_C_mul,hr,one_mul,one_mul,two_mul]
        simpa [average,Auxiliary.diag] using ht
      intro j hj hne
      refine coeff_eq_zero_of_natDegree_lt ((h m j).trans_lt ?_)
      rw [mem_range] at hj; omega
    intro i hi hne
    rw [finsetSum_coeff]
    refine sum_eq_zero fun j hj => coeff_eq_zero_of_natDegree_lt ((h i j).trans_lt ?_)
    rw [mem_range] at hi hj; omega
  have hd' := le_antisymm hle (le_natDegree_of_ne_zero (by rw [hc];exact one_ne_zero))
  exact ⟨by rw [Monic,leadingCoeff,hd',hc], hd'⟩

theorem diff_low {η : ℂ} (hη : sinh η ≠ 0) (s k : ℕ) (x : Point n)
    (R : ℂ[X]) {a : ℕ} (ha : 2*n ≤ a) :
    (diffForm (cosh η) (n-k*s) (2*n-(n-k*s)) (hValue s k x) R).coeff a = 0 := by
  have hh : exp η * exp (-η) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  have hn : exp η ≠ exp (-η) := fun e => hη (by rw [sinh,e]; ring)
  rw [diffForm,finsetSum_coeff]
  refine sum_eq_zero fun i _ => ?_
  rw [finsetSum_coeff]
  refine sum_eq_zero fun j hj => ?_
  by_cases ht : 2*n-(n-k*s) ≤ i
  · rw [h_high s k i x ht,zero_mul,map_zero,zero_mul,coeff_zero]
  rw [coeff_C_mul]
  have hd := (diffK_head (two_cosh η) hh hn i j).1
  rw [mem_range] at hj
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : i+j < a)),mul_zero]

end XXZ.Step61.Limit

end
end
section
-- PhaseThreeLimitTop

/-! The top coefficient is one, so all lower coefficient equations
are equivalent to the polynomial equation. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Limit
open Auxiliary Step60.Fusion
variable {n s k m r : ℕ}


open Complex

theorem equation_top {η : ℂ} (hη : sinh η ≠ 0) (hk : k*s ≤ n) {ℓ : ℂ[X]}
    (hl : ℓ.natDegree = s) (hs : 0 < s) (hlc : ℓ.leadingCoeff ^ 2 = 1)
    (x : Point n) (i : ℕ) (hi : 2*n ≤ i) :
    (equation (cosh η) ℓ s k x).coeff i = if i = 2*n then 1 else 0 := by
  let m := n-k*s
  let p := prodForm (cosh η) m (monicValue (2*k) m x)
  let f := monicValue 0 (2*k) x
  obtain ⟨hp,hd⟩ := prod_degree η (monic_deg (2*k) m x).1 (monic_deg (2*k) m x).2
  obtain ⟨hf,he⟩ := monic_deg 0 (2*k) x
  have hℓ : ℓ.natDegree ≠ 0 := by omega
  have hc : (f.comp ℓ).Monic := by
    rw [Monic,leadingCoeff_comp hℓ]
    unfold f
    rw [hf.leadingCoeff,he,pow_mul,hlc,one_pow,mul_one]
  have hprod : (p * f.comp ℓ).natDegree = 2*n := by
    rw [natDegree_mul hp.ne_zero hc.ne_zero,hd,natDegree_comp,hl,he,mul_assoc]
    omega
  rw [equation,coeff_add,diff_low hη s k x _ hi,add_zero]
  change (p * f.comp ℓ).coeff i = _
  split
  · rename_i he'
    rw [he',←hprod]
    exact hp.mul hc
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem ell_degree (hs : 0 < s) (r : ℕ) :
    (orbitEll s r).natDegree = s ∧ (orbitEll s r).leadingCoeff^2 = 1 := by
  obtain ⟨hm,hd⟩ := orbitZ_monic hs
  have hu : 0 < (orbitZ s).degree := by
    rw [degree_eq_natDegree hm.ne_zero,hd];exact_mod_cast hs
  rw [orbitEll,natDegree_C_mul (by simp),natDegree_sub_C,hd,leadingCoeff_mul,
    leadingCoeff_C,(hm.sub_of_left (degree_C_le.trans_lt hu)).leadingCoeff,mul_one]
  rw [← pow_mul,mul_comm r 2,pow_mul]
  simp

theorem site_equation (hs : 2 ≤ s) (hr : r.Coprime s) (hk : k*s ≤ n)
    (x y : Point n) :
    (∀ i, MvPolynomial.eval x (coeffs (cosh (angle r s)) (orbitEll s r) n s k i) = y i) ↔
    equation (cosh (angle r s)) (orbitEll s r) s k x = monicValue 0 (2*n) y := by
  have hs' : 0 < s := by omega
  have hη : sinh (angle r s) ≠ 0 := by
    simpa using angle_regular hs' hr 1 (by omega) (by omega)
  have hr' (i : Id n) : (monicValue 0 (2*n) y).coeff i.val = y i := by
    simp [monic_coeff,monicVar,variableAt,i.isLt]
  constructor
  · intro h
    ext i
    by_cases hi : i < 2*n
    · exact (agrees _ _ _ _ _ ⟨i,hi⟩).trans ((h ⟨i,hi⟩).trans (hr' ⟨i,hi⟩).symm)
    rw [equation_top hη hk (ell_degree hs' r).1 hs' (ell_degree hs' r).2 x i (by omega)]
    simp [monic_coeff,monicVar,hi,apply_ite (MvPolynomial.eval y)]
  · intro h i
    rw [←agrees,h,hr']

end XXZ.Step61.Limit

end
end
section
-- PhaseThreeLimitInterpret

/-! Identify the kernels at the shifted arguments of the actual
model. The equality multiplied by v−w is valid also for v=w. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Limit
open Auxiliary Step60.Fusion
variable {n s k m r : ℕ}


open Complex Step37.FcWronskian

theorem prod_eval {v w y z : ℂ} (hs : (argSum z).eval y = v+w)
    (hp : (argProd z).eval y = v*w) (R : ℂ[X]) (hd : R.natDegree = m) :
    (prodForm z m R).eval y = R.eval v * R.eval w := by
  subst m
  have e (r : ℂ) : R.eval r = ∑ i ∈ range (R.natDegree+1), R.coeff i * r^i :=
    by rw [eval_eq_sum_range]
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [two_mul (R.eval v * R.eval w),show R.eval v*R.eval w + R.eval v*R.eval w =
    R.eval v*R.eval w + R.eval w*R.eval v by ring, e v,e w]
  simp only [prodForm,eval_finsetSum,eval_mul,eval_C]
  rw [mul_sum,sum_mul,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  linear_combination R.coeff i * R.coeff j * (kernels_eval hs hp i j).1

theorem diff_eval {v w y z : ℂ} (hs : (argSum z).eval y = v+w)
    (hp : (argProd z).eval y = v*w) (R : ℂ[X]) (hd : R.natDegree = m)
    (s k : ℕ) (x : Point n) :
    (v-w)*(diffForm z m (2*n-(n-k*s)) (hValue s k x) R).eval y =
    (1+y)*((hValue s k x).eval v * R.eval w - (hValue s k x).eval w * R.eval v) := by
  subst m
  let D := 2*n-(n-k*s)
  let H := hValue s k x
  have e (r : ℂ) : R.eval r = ∑ i ∈ range (R.natDegree+1), R.coeff i * r^i :=
    by rw [eval_eq_sum_range]
  have h (r : ℂ) : H.eval r = ∑ i ∈ range (D+1), H.coeff i * r^i := by
    simp only [H,h_coeff]
    exact pack_eval _ _ _
  change (v-w)*(diffForm z _ D H R).eval y = (1+y)*(H.eval v * R.eval w - H.eval w * R.eval v)
  rw [h v,h w,e v,e w]
  simp only [diffForm,eval_finsetSum,eval_mul,eval_C]
  rw [sum_mul,sum_mul,←sum_sub_distrib,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  linear_combination H.coeff i * R.coeff j * (kernels_eval hs hp i j).2

theorem equation_eval (s k : ℕ) (ℓ : ℂ[X]) (x : Point n) (u η : ℂ) :
    let v := Step37.FcWronskian.s (u+η/2)
    let w := Step37.FcWronskian.s (u-η/2)
    let y := Step37.FcWronskian.s u
    let R := monicValue (2*k) (n-k*s) x
    let H := hValue s k x
    (v-w) * (equation (cosh η) ℓ s k x).eval y =
      (v-w) * (R.eval v * R.eval w) * (monicValue 0 (2*k) x).eval (ℓ.eval y) +
      (1+y)*(H.eval v*R.eval w-H.eval w*R.eval v) := by
  have hd := (monic_deg (2*k) (n-k*s) x).2
  dsimp only [equation]
  rw [eval_add,eval_mul,eval_comp,prod_eval (argSum_eval u η) (argProd_eval u η) _ hd,mul_add,
    diff_eval (argSum_eval u η) (argProd_eval u η) _ hd]
  ring

theorem rational_rows (hs : 2 ≤ s) (d : ℕ) (z : ℕ → ℂ)
    (hz : ∀ r ≤ n/s, Off (z r)) :
    let F := coeffs (cosh (angle d s)) (orbitEll s d) n s
    ∃ b : Polys n, b ≠ 0 ∧ ∀ y : Point n, MvPolynomial.eval y b ≠ 0 →
      Good s z F y ∧ (Branches s z F y → PhaseThreeCount.Rows n s (counts F y)) :=
  general_rows (by omega : 0 < s) z hz _

end XXZ.Step61.Limit

end
end
