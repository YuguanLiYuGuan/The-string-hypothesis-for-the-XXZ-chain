import XXZ.PhaseThreeShapeCenters
import XXZ.PhaseThreeForward
import XXZ.PhaseThreeInvert
import XXZ.Step36Germ

/-! Step 40 §4.2. Every quadratic term is obtained before extracting
individual roots, using the crossing polynomial of Step 14. This also
pairs the roots when a fixed point ±q is repeated. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.Step42.Shape

open Step33 Step37 Step37.Reduce Polynomial Matrix Step61.Fixed.Comparison

variable {n : ℕ} {q : ℂ} {τ : Word n → ℕ → ℂ}

theorem Joint.forward_exists (h : Joint q τ) (hp : (‖q‖:ℂ) = q) (hne : q ≠ 0)
    (hs : ‖q‖ < 1) (w : Word n) :
    ∃ c : ℕ → ℂ, ∀ z : ℂ, scalar τ w z =
      ∑ j ∈ range (2*n+1), (z^j * (1-(q+q⁻¹)*z+z^2)^(2*n-j)) * c j := by
  let η := -Real.log ‖q‖
  have hη : 0 < η := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hne) hs)
  obtain ⟨B,_,hB⟩ := exists_inversion (2*n) n hη
  have hq : Complex.exp (-(η:ℂ)) = q := by
    simp only [η,Complex.ofReal_neg,neg_neg,← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.mpr hne),hp]
  have hx : 2 * Complex.cosh η = q + q⁻¹ := by
    rw [Complex.two_cosh,← hq,← Complex.exp_neg,neg_neg,add_comm]
  have hf := Matches.poly_eq (n:=n) (B:=B) hB hη
  rw [hx] at hf
  obtain ⟨v,hv⟩ := h
  obtain ⟨s,hv'⟩ := Function.ne_iff.mp (v.ne_zero w)
  change v w s ≠ 0 at hv'
  refine ⟨fun j => (B j *ᵥ v w) s / v w s,fun z => ?_⟩
  have he : (transferPoly n).map (tr_ev (q+q⁻¹) z) =
      ∑ j ∈ range (2*n+1), (z^j*(1-(q+q⁻¹)*z+z^2)^(2*n-j)) • B j := by
    calc
      _ = (sitePoly n (q+q⁻¹)).map (evalRingHom z) := by
        ext a b
        simp only [sitePoly,Matrix.map_apply,coe_evalRingHom,eval_map,tr_ev_apply]
      _ = _ := by
        rw [← hf]
        ext a b
        simp only [forward,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
          smul_eq_mul,coe_evalRingHom,eval_finsetSum,eval_mul,eval_pow,eval_X,
          eval_C,Reduce.kappa,eval_add,eval_sub,eval_one]
  have he' := congrArg (fun A : Sq n ℂ => (A *ᵥ v w) s) he
  simp only [← opC_sum,sum_mulVec,smul_mulVec,hv,smul_smul,Pi.smul_apply,
    smul_eq_mul,Finset.sum_apply] at he'
  apply mul_right_cancel₀ hv'
  rw [scalar,Finset.sum_mul,he',Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by field_simp

private theorem homogeneous {L : ℕ} (c : ℕ → ℂ) (hc : c 0 = 2) :
    ∃ a : Fin L → ℂ, ∀ z u : ℂ, (∑ j ∈ range (L+1), (z^j*u^(L-j))*c j) =
      2 * ∏ i, (u - a i*z) := by
  let p : ℂ[X] := ∑ j ∈ range (L+1), C (c j) * X^j
  have hd : p.natDegree ≤ L := by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => natDegree_mul_le.trans ?_
    rw [natDegree_C,natDegree_X_pow,zero_add]
    exact Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hp (z : ℂ) : p.eval z = ∑ j ∈ range (L+1), c j * z^j := by
    simp only [p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  have hz : p.eval 0 = 2 := by
    rw [hp,sum_eq_single 0]
    · simp [hc]
    · intro j _ hj
      rw [zero_pow hj,mul_zero]
    · simp
  obtain ⟨a,ha⟩ := factor_constant p hd hz
  refine ⟨a,fun z u => ?_⟩
  let F : ℂ[X] := ∑ j ∈ range (L+1), C (z^j) * X^(L-j) * C (c j)
  let G : ℂ[X] := C 2 * ∏ i, (X - C (a i*z))
  have he : F = G := by
    apply eq_of_infinite_eval_eq
    refine (Set.finite_singleton (0:ℂ)).infinite_compl.mono ?_
    intro t ht
    change t ≠ 0 at ht
    change F.eval t = G.eval t
    simp only [F,G,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_prod,eval_sub]
    calc
      _ = t^L * p.eval (z/t) := by
        rw [hp,mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [div_pow]
        field_simp
        conv_rhs => rw [← Nat.sub_add_cancel hj',pow_add]
        ring
      _ = _ := by
        rw [ha,mul_left_comm,show t^L = ∏ _ : Fin L, t by simp,
          ← prod_mul_distrib]
        congr 1
        exact prod_congr rfl fun i _ => by field_simp
  have := congrArg (eval u) he
  simpa only [F,G,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_prod,eval_sub] using this

theorem Joint.quadratics (h : Joint q τ) (hn : 2 ≤ n) (hp : (‖q‖:ℂ) = q) (hne : q ≠ 0)
    (hs : ‖q‖ < 1) (w : Word n) :
    ∃ f : Fin (2*n) × Bool → ℂ,
      (∀ k, f (k,true) * f (k,false) = q^2) ∧
      ∀ Y : ℂ, scalar τ w (q*Y) = 2 * ∏ i, (1 - f i*Y) := by
  obtain ⟨c,hc⟩ := h.forward_exists hp hne hs w
  have hc' : c 0 = 2 := by
    have he := hc 0
    rw [scalar_zero hn h,sum_eq_single 0] at he
    · simpa using he.symm
    · intro j _ hj
      rw [zero_pow hj,zero_mul,zero_mul]
    · simp
  obtain ⟨a,ha⟩ := homogeneous (L := 2*n) c hc'
  let d (k) := q * (a k + (q+q⁻¹))
  choose e he using fun k => IsAlgClosed.exists_pow_nat_eq
    (d k ^ 2 - 4*q^2) (by decide : 0 < 2)
  let f (i : Fin (2*n) × Bool) := if i.2 then (d i.1+e i.1)/2 else (d i.1-e i.1)/2
  have hm (k) : f (k,true) * f (k,false) = q^2 := by
    simp only [f,ite_true,Bool.false_eq_true,ite_false]
    linear_combination -he k / 4
  refine ⟨f,hm,fun Y => ?_⟩
  rw [hc,ha,Fintype.prod_prod_type]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  rw [Fintype.prod_bool]
  have hsum : f (k,true) + f (k,false) = d k := by
    simp only [f,ite_true,Bool.false_eq_true,ite_false]
    ring
  unfold d at hsum
  linear_combination -Y^2 * hm k + Y * hsum

end XXZ.Step42.Shape

/-! Match inverse roots with multiplicity and split off specified
nonzero roots, one per reciprocal pair. -/
namespace XXZ.Step42.Shape

open Polynomial

variable {I J : Type} [Fintype I] [Fintype J] {L : ℕ}

theorem match_products (f : I → ℂ) (g : J → ℂ) (hc : Fintype.card I = Fintype.card J)
    (he : ∀ Y : ℂ, ∏ i, (1-f i*Y) = ∏ j, (1-g j*Y)) :
    ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  classical
  let u := Fintype.equivOfCardEq hc
  have hp : ∏ i, (X-C (f i)) = ∏ i, (X-C (g (u i))) := by
    apply eq_of_infinite_eval_eq
    refine (Set.finite_singleton (0:ℂ)).infinite_compl.mono ?_
    intro z hz
    change z ≠ 0 at hz
    change eval z _ = eval z _
    have hr (a : ℂ) : z-a = z*(1-a*z⁻¹) := by field_simp
    simp only [eval_prod,eval_sub,eval_X,eval_C,hr]
    rw [prod_mul_distrib,prod_mul_distrib,he,Equiv.prod_comp u (fun j => 1-g j*z⁻¹)]
  obtain ⟨ρ,hρ⟩ := Pencil.exists_perm_of_prod_eq (f := f) (g := g ∘ u) hp
  exact ⟨ρ.trans u,hρ⟩

def quad (q s Y : ℂ) := 1-s*Y+q^2*Y^2
def pairSum (q y : ℂ) := y + q^2/y

theorem split_active {q : ℂ} (e : Fin L × Bool ≃ I)
    (v : I → ℂ) (h : ∀ k, v (e (k,true)) * v (e (k,false)) = q^2)
    (u : J → I) (hu : Function.Injective u) (hne : ∀ j, v (u j) ≠ 0)
    (hprod : ∀ i j, v (u i) * v (u j) ≠ q^2) :
    Fintype.card J ≤ L ∧
    ∃ l : Fin (L-Fintype.card J) → Bool → I,
      (∀ k b, l k b ∉ Set.range u) ∧
      (∀ k, v (l k true) * v (l k false) = q^2) ∧
      ∀ Y, ∏ i, (1-v i*Y) =
        (∏ j, quad q (pairSum q (v (u j))) Y) *
        ∏ k, quad q (v (l k true) + v (l k false)) Y := by
  classical
  let f (i : J) := (e.symm (u i)).1
  let t (i : J) := (e.symm (u i)).2
  have hi (i : J) : e (f i,t i) = u i := e.apply_symm_apply _
  have hf : Function.Injective f := by
    intro i j hij
    apply hu
    have he := h (f j)
    have hn := hprod i j
    rw [← hi i,← hi j,hij] at hn ⊢
    revert hn
    cases t i <;> cases t j <;> intro hn <;> first | rfl | exact (hn he).elim | exact (hn ((mul_comm _ _).trans he)).elim
  let d := L - Fintype.card J
  let K := {k : Fin L // k ∉ Set.range f}
  let _ : Fintype (Set.range f) := Subtype.fintype _
  let a := Equiv.ofInjective f hf
  have hk : Fintype.card (Fin d) = Fintype.card K := by
    unfold K
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_fin,← Fintype.card_congr a]
  let b := Fintype.equivOfCardEq hk
  let F (k : Fin L) := v (e (k,true)) + v (e (k,false))
  have ho (j : J) : F (f j) = pairSum q (v (u j)) := by
    have hv := h (f j)
    unfold F pairSum
    have hj := hne j
    rw [← hi j] at hj ⊢
    revert hj
    cases t j <;> intro hj <;> field_simp <;> linear_combination hv
  refine ⟨by simpa using Fintype.card_le_of_injective f hf,
    fun k z => e ((b k).val,z),?_,fun k => h _,fun Y => ?_⟩
  · rintro k z ⟨j,hj⟩
    exact (b k).property ⟨j,by simp [f,hj]⟩
  let P (k : Fin L) := quad q (F k) Y
  calc
    _ = ∏ k, P k := by
      rw [← Equiv.prod_comp e (fun i => 1-v i*Y),Fintype.prod_prod_type]
      refine prod_congr rfl fun k _ => ?_
      rw [Fintype.prod_bool]
      unfold P quad F
      rw [← h k]
      ring
    _ = (∏ j, P (f j)) * ∏ k, P (b k).val := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun k => k ∈ Set.range f)]
      exact congrArg₂ (· * ·) (Equiv.prod_comp a (fun k => P k.val)).symm
        (Equiv.prod_comp b (fun k => P k.val)).symm
    _ = _ := by simp only [P,ho]; rfl

end XXZ.Step42.Shape

/-! The three groups of pair sums in Step 42 (6). The paired roots near
zero are allowed to exchange labels with one another. -/
namespace XXZ.Step42.Shape

open Step33 Asymptotics

theorem Bound.pick {I : Type} [Fintype I] {q : Sequence} {a : ℝ}
    (f : I → ℕ → ℂ) (p : I → Prop) (hf : ∀ j, p j → Bound q (f j) a)
    (j : ℕ → I) (hj : ∀ᶠ i in atTop, p (j i)) :
    Bound q (fun i => f (j i) i) a := by
  classical
  let s := univ.filter p
  let g (i : ℕ) := ∑ k ∈ s, ‖f k i‖
  have he : g =O[atTop] (fun i => ‖q.q i‖ ^ a) := by
    have ht := Asymptotics.IsBigO.sum (A := fun k i => ‖f k i‖) (s := s)
      (fun k hk => Asymptotics.IsBigO.norm_left (hf k (mem_filter.mp hk).2))
    exact ht.congr_left fun i => by simp only [g,Finset.sum_apply]
  refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound' ?_) he
  filter_upwards [hj] with i hi
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold g; positivity : 0 ≤ g i)]
  exact single_le_sum (f := fun k => ‖f k i‖) (fun _ _ => norm_nonneg _)
    (mem_filter.mpr ⟨mem_univ _,hi⟩)

theorem pairSum_bound {q : Sequence} {y : ℕ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hl : Tendsto y atTop (𝓝 a)) (hb : Bound q (fun i => y i - a) 1) :
    Bound q (fun i => pairSum (q.q i) (y i) - a) 1 := by
  have h : Bound q q.q 1 := by
    apply Asymptotics.IsBigO.of_bound'
    filter_upwards with i
    simp
  have h₂ := ((Scaled.zero q (hl.inv₀ ha)).bound.bounded_mul (h.pow 2)).mono
    (by norm_num : (1:ℝ) ≤ (↑(2:ℕ):ℝ)*1)
  apply Bound.congr (Asymptotics.IsBigO.add hb h₂)
  filter_upwards with i
  simp only [pairSum,div_eq_mul_inv]
  ring

namespace Roots
variable {n H : ℕ} (r : Roots n H) (w : Word n)

abbrev Index := Fin (r.a w) ⊕ Fin (r.b w)
abbrev Main := Fin (r.a w) ⊕ Unit

def all : r.Index w → ℕ → ℂ := Sum.elim (r.y w) (r.z w)

def main (m : Fin (r.b w)) : r.Main w → r.Index w := Sum.map id (fun _ => m)

theorem all_factor (i : ℕ) (Y : ℂ) :
    scalar (r.τ i) w (r.q.q i * Y) = 2*∏ j, (1-r.all w j i*Y) := by
  rw [r.factor,Fintype.prod_sum_type,mul_assoc,mul_comm (∏ j, (1-r.z w j i*Y))]
  rfl

theorem main_injective (m : Fin (r.b w)) : Function.Injective (r.main w m) := by
  rintro (i|⟨⟩) (j|⟨⟩) h <;> simp_all [main]

theorem not_main (hn : 2 ≤ n) {m : Fin (r.b w)} (hm : r.z₀ w m = 1/2)
    (i : r.Index w) (hi : i ∉ Set.range (r.main w m)) :
    Bound r.q (r.all w i) 1 := by
  cases i with
  | inl i => exact (hi ⟨.inl i,rfl⟩).elim
  | inr i =>
    apply r.zero_bound hn
    exact (r.far_cases hn w i).resolve_right fun he =>
      hi ⟨.inr (),by rw [(r.middle hn w).unique he hm];rfl⟩

theorem main_limit {m : Fin (r.b w)} (hm : r.z₀ w m = 1/2) (j : r.Main w) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (r.all w (r.main w m j)) atTop (𝓝 c) := by
  cases j with
  | inl i => exact ⟨1,one_ne_zero,r.y_lim w i⟩
  | inr i => exact ⟨r.z₀ w m,by rw [hm];norm_num,r.z_lim w m⟩

theorem main_good {m : Fin (r.b w)} (hm : r.z₀ w m = 1/2) :
    ∀ᶠ i in atTop, (∀ j, r.all w (r.main w m j) i ≠ 0) ∧
      ∀ j k, r.all w (r.main w m j) i * r.all w (r.main w m k) i ≠ r.q.q i^2 := by
  choose c hn ht using r.main_limit w hm
  apply Eventually.and
  · exact eventually_all.mpr fun j => (ht j).eventually_ne (hn j)
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro k
  have h := ((ht j).mul (ht k)).sub (r.q.limit.pow 2)
  have he : c j * c k - (0:ℂ)^2 ≠ 0 := by simpa using mul_ne_zero (hn j) (hn k)
  filter_upwards [h.eventually_ne he] with i hi
  exact sub_ne_zero.mp hi

theorem pairs (hn : 2 ≤ n) (hq : ∀ i, ‖r.q.q i‖ < 1) (hc : r.a w + r.b w = 2*(2*n))
    (i : ℕ) :
    ∃ e : Fin (2*n) × Bool ≃ r.Index w, ∀ k,
      r.all w (e (k,true)) i * r.all w (e (k,false)) i = r.q.q i^2 := by
  obtain ⟨f,hf,he⟩ := (r.joint i).quadratics hn (r.positive i) (r.q.ne i) (hq i) w
  have hh : Fintype.card (Fin (2*n) × Bool) = Fintype.card (r.Index w) := by
    simp only [Index,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_sum,hc]
    omega
  obtain ⟨e,h⟩ := match_products f (fun j => r.all w j i) hh (fun Y =>
    mul_left_cancel₀ two_ne_zero ((he Y).symm.trans (r.all_factor w i Y)))
  exact ⟨e,fun k => (congrArg₂ (· * ·) (h (k,true)) (h (k,false))).symm.trans (hf k)⟩

end Roots
end XXZ.Step42.Shape

/-! Actual pair sums for the three centers 1, 1/2 and 0. -/
namespace XXZ.Step42.Shape

open Step33 Asymptotics

namespace Roots
variable {n H : ℕ} (r : Roots n H) (w : Word n)

def first (j : Fin (r.a w)) (i : ℕ) := pairSum (r.q.q i) (r.y w j i)
def center (j : Fin (r.b w)) (i : ℕ) := pairSum (r.q.q i) (r.z w j i)

theorem first_bound (hn : 2 ≤ n) (j : Fin (r.a w)) :
    Bound r.q (fun i => r.first w j i - 1) 1 := by
  apply pairSum_bound one_ne_zero (r.y_lim w j)
  have h := ((r.leading w j).bound.mono (r.one_le hn w j))
  apply Bound.congr (Asymptotics.IsBigO.neg_left h)
  filter_upwards with i
  simp

theorem center_bound (hn : 2 ≤ n) {j : Fin (r.b w)} (hj : r.z₀ w j = 1/2) :
    Bound r.q (fun i => r.center w j i - 1/2) 1 := by
  have hl := r.z_lim w j
  rw [hj] at hl
  exact pairSum_bound (by norm_num) hl (r.middle_bound hn w j hj)

theorem x_eq (j : Fin (r.a w)) (i : ℕ) :
    r.x w j i = r.first w j i * (r.first w j i - 1 - r.q.q i ^ 2) := rfl

structure Groups where
  m : Fin (r.b w)
  hm : r.z₀ w m = 1/2
  d : ℕ
  card : r.a w+1+d = 2*n
  last : Fin d → ℕ → ℂ
  last_bound : ∀ j, Bound r.q (last j) 1
  factor : ∀ᶠ i in atTop, ∀ Y : ℂ, scalar (r.τ i) w (r.q.q i * Y) =
    2 * (((∏ j, quad (r.q.q i) (r.first w j i) Y) * quad (r.q.q i) (r.center w m i) Y) *
      ∏ k, quad (r.q.q i) (last k i) Y)

set_option maxHeartbeats 500000 in
theorem groups (hn : 2 ≤ n) (hq : ∀ i, ‖r.q.q i‖ < 1)
    (hc : r.a w + r.b w = 2*(2*n)) : Nonempty (r.Groups w) := by
  classical
  obtain ⟨m,hm,_⟩ := r.middle hn w
  let _ : Nonempty (r.Index w) := ⟨.inr m⟩
  choose e he using r.pairs w hn hq hc
  let u := r.main w m
  let Good (i : ℕ) := (∀ j, r.all w (u j) i ≠ 0) ∧
    ∀ j k, r.all w (u j) i * r.all w (u k) i ≠ r.q.q i^2
  have hg : ∀ᶠ i in atTop, Good i := r.main_good w hm
  have hs (i) (hi : Good i) := split_active (e i) (fun j => r.all w j i) (he i)
    u (r.main_injective w m) hi.1 hi.2
  have hcard : Fintype.card (r.Main w) ≤ 2*n := by
    obtain ⟨i,hi⟩ := hg.exists
    exact (hs i hi).1
  choose! b hb _ hm' using fun i hi => (hs i hi).2
  refine ⟨⟨m,hm,2*n-Fintype.card (r.Main w),?_,
    fun k i => r.all w (b i k true) i + r.all w (b i k false) i,?_,?_⟩⟩
  · simpa [Main] using Nat.add_sub_of_le hcard
  · intro k
    have h (t : Bool) : Bound r.q (fun i => r.all w (b i k t) i) 1 :=
      Bound.pick (r.all w) (fun j => j ∉ Set.range u) (r.not_main w hn hm)
        (fun i => b i k t) (hg.mono fun i hi => hb i hi k t)
    exact IsBigO.add (h true) (h false)
  · filter_upwards [hg] with i hi Y
    rw [r.all_factor,hm' i hi Y,Fintype.prod_sum_type,Fintype.prod_unique (ι := Unit)]
    rfl

end Roots
end XXZ.Step42.Shape
