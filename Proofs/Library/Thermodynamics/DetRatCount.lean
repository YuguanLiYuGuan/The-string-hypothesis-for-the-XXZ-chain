import XXZ.PhaseThreeAuxEval
import XXZ.PhaseThreeAngleEndpoint

/-! Step 60, isotropic §2. For degrees p < b keep the unused coefficient
at position p of the second polynomial as a dummy variable. The first
output is this variable. All other outputs are the coefficients of the
rational difference quotient. Its kernel is multiplied by X for the
indexing convention used by PhaseThreeAuxKernel. -/
noncomputable section
open Finset MvPolynomial
namespace XXZ.Step65.Det.Isotropic.Rational
open Step61.Auxiliary Step37.WeightedMap
variable {p b : ℕ}
local notation "M" => MvPolynomial (Idx p b) ℂ

def weight (i : Idx p b) := if eqIndex i = 0 then b-p else out i

def system (G : Kernel) (i : Idx p b) :=
  if eqIndex i = 0 then A p b else site 0 G i

theorem dummy (x : Idx p b → ℂ) (k : ℕ) :
    eval x (weightedHomogeneousComponent wt k (A p b)) =
      if b-p = k then eval x (A p b) else 0 := by
  have he : substitute wt x (A p b) = Polynomial.C (eval x (A p b)) * Polynomial.X^(b-p) := by
    apply Polynomial.funext
    intro t
    rw [substitute_eval,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C,mul_comm,A_scale]
  rw [←sub_coeff,he,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  split <;> simp_all only [eq_comm,ite_true,ite_false,mul_one,mul_zero]

theorem leading (G : Kernel) (h : p < b) (i : Idx p b) (k : ℕ) (hk : weight i ≤ k)
    (x : Idx p b → ℂ) :
    eval x (weightedHomogeneousComponent wt k (system G i)) =
      if weight i = k then
        if eqIndex i = 0 then eval x (A p b)
        else eval x (main (diag 0) (diag G) i)
      else 0 := by
  simp only [system,weight] at *
  split
  · exact dummy x k
  · next hi =>
    rw [component_site _ _ h.le i k (by simpa [hi] using hk),main,top_component _ _ h.le]
    rfl

theorem unique (G : Kernel) (h : p < b) (hg : Skew (diag G)) (x : Idx p b → ℂ)
    (hx : ∀ i, eval x (weightedHomogeneousComponent wt (weight i) (system G i)) = 0) :
    x = 0 := by
  simp only [fun i => leading G h i _ le_rfl x,ite_true] at hx
  have ha : eval x (A p b) = 0 := by
    simpa [eqIndex] using hx (finSumFinEquiv.symm ⟨0,by omega⟩)
  apply top_only (fun _ _ => 1) (diag G) h.le (fun _ => rfl) hg x
  intro l hl
  by_cases h0 : l = 0
  · have he : diag G 0 0 = 0 := (hg.zero 0 0).mpr rfl
    simp [top_eval,ha,h0,mixed,he]
  let i : Idx p b := finSumFinEquiv.symm ⟨l,hl⟩
  have hi : eqIndex i = l := by simp [eqIndex,i]
  simpa only [main,hi,ite_eq_right h0,top_eval,ha,zero_mul,zero_add] using hx i

theorem dim_mul {n p : ℕ} (h : p ≤ n) :
    Angle.dimension n p * (p.factorial * (2*n-p+1).factorial) =
      (2*n-p+1-p) * (2*n).factorial := by
  let b := 2*n-p
  have hb : b+p = 2*n := by omega
  have ht : Angle.prev n p * (b+1) = (2*n).choose p * p := by
    cases p with
    | zero => simp [Angle.prev]
    | succ p =>
      simp only [Angle.prev,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      rw [Nat.choose_succ_right_eq,show b+1 = 2*n-p by unfold b;omega]
  have hu : Angle.dimension n p * (b+1) = (2*n).choose p * (b+1-p) := by
    have he := congrArg (· * (b+1)) (Angle.dim_add h)
    rw [add_mul,ht] at he
    rw [Nat.mul_sub]
    omega
  change Angle.dimension n p * (p.factorial * (b+1).factorial) = _
  rw [Nat.factorial_succ,show Angle.dimension n p * (p.factorial * ((b+1) * b.factorial)) =
      Angle.dimension n p * (b+1) * (p.factorial*b.factorial) by ring,hu]
  have hh := Nat.add_choose_mul_factorial_mul_factorial b p
  rw [hb] at hh
  rw [←hh]
  unfold b
  ring

theorem descending (n : ℕ) : ∏ i : Fin n, (n-i.val) = n.factorial := by
  rw [Fin.prod_univ_eq_prod_range (fun i => n-i),Nat.factorial_eq_prod_range_add_one,
    ←prod_range_reflect (fun i => i+1)]
  exact prod_congr rfl fun i hi => by rw [mem_range] at hi; omega

theorem weight_prod {d : ℕ} (h : p+b = d+1) :
    ∏ i : Idx p b, weight i = (b-p)*d.factorial := by
  let f (n : ℕ) (i : Fin n) := if i.val = 0 then b-p else n-i.val
  change ∏ i : Idx p b, f (p+b) (finSumFinEquiv i) = _
  rw [Equiv.prod_comp,h,Fin.prod_univ_succ]
  simp only [f,Fin.val_zero,ite_true,Fin.val_succ,Nat.succ_ne_zero,ite_false,
    Nat.add_sub_add_right,descending]

theorem general_count {n : ℕ} (G : Kernel) (h : p ≤ n) (hg : Skew (diag G)) :
    Module.Finite (ring (@system p (2*n-p+1) G)) (MvPolynomial (Idx p (2*n-p+1)) ℂ) ∧
      General (@system p (2*n-p+1) G) (Angle.dimension n p) := by
  let b := 2*n-p+1
  have hp : p < b := by unfold b;omega
  have hd : ∀ i : Idx p b, ∀ k, weight i < k →
      weightedHomogeneousComponent wt k (system G i) = 0 := by
    intro i k hk
    apply MvPolynomial.funext
    intro x
    rw [leading G hp i k hk.le,ite_eq_right hk.ne,map_zero]
  have ho (i : Idx p b) : 0 < weight i := by
    unfold weight
    split <;> [omega; exact out_pos _]
  have hf := finite wt (fun i => (wt_pos i).ne') weight ho (system G) hd (unique G hp hg)
  have hi : ∏ i : Idx p b, wt i = p.factorial*b.factorial := by
    rw [Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (descending p) (descending b)
  have hr := rank_mul_weight wt weight wt_pos ho (system G) hd (unique G hp hg)
  rw [hi,weight_prod (show p+b = 2*n+1 by unfold b;omega),←dim_mul h] at hr
  have hh := Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos b)) hr
  exact ⟨hf,hh ▸ general (@system p b G)⟩

end XXZ.Step65.Det.Isotropic.Rational

end

/-! Step 60 §2, rational divided differences for z₊=(w+1/2)^2 and
z₋=(w-1/2)^2. We follow the polynomial recurrence in
PhaseThreeAuxLucas and PhaseThreeAuxPair. This kernel includes a factor X
for the dummy output used by the weighted map. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Det.Isotropic.Rational
open Step61.Auxiliary
variable {p b : ℕ}

def s : ℂ[X] := C 2 * X + C (1/2)
def t : ℂ[X] := (X-C (1/4))^2

def powers : ℕ → ℂ[X]
  | 0 => 0
  | 1 => X
  | i+2 => powers (i+1)*s - powers i*t

def K : Kernel := fun i j =>
  if i ≤ j then -(t^i * powers (j-i)) else t^j * powers (i-j)

theorem t_head (k : ℕ) : (t^k).natDegree ≤ 2*k ∧ (t^k).coeff (2*k) = 1 := by
  have he : (t^k).natDegree = 2*k := by
    rw [t,←pow_mul,(monic_X_sub_C _).natDegree_pow,natDegree_X_sub_C,mul_one]
  exact ⟨he.le,by rw [← he]; exact (((monic_X_sub_C _).pow _).pow _).coeff_natDegree⟩

theorem powers_head (j : ℕ) :
    (powers j).natDegree ≤ j ∧ (powers j).coeff j = j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [powers]
  | one => simp [powers]
  | more j h₀ h₁ =>
    have h : s.natDegree ≤ 1 ∧ s.coeff 1 = 2 := by
      refine ⟨natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans natDegree_X_le)
        (by simp),?_⟩
      simp [s]
    have g : t.natDegree ≤ 2 ∧ t.coeff 2 = 1 := by simpa using t_head 1
    rw [powers]
    constructor
    · exact (natDegree_sub_le_of_le (natDegree_mul_le_of_le h₁.1 h.1)
        (natDegree_mul_le_of_le h₀.1 g.1)).trans (le_of_eq (max_self _))
    · rw [coeff_sub,coeff_mul_add_eq_of_natDegree_le h₀.1 g.1,
        show j+2=j+1+1 by omega,coeff_mul_add_eq_of_natDegree_le h₁.1 h.1,
        h₀.2,h₁.2,g.2,h.2,mul_one]
      push_cast
      ring

theorem shift_head {i j : ℕ} (h : i ≤ j) :
    (t^i * powers (j-i)).natDegree ≤ i+j ∧
      (t^i * powers (j-i)).coeff (i+j) = (j:ℂ)-i := by
  obtain ⟨hp,he⟩ := t_head i
  obtain ⟨hq,hd⟩ := powers_head (j-i)
  have eq : i+j = 2*i+(j-i) := by omega
  exact ⟨(natDegree_mul_le_of_le hp hq).trans_eq eq.symm,
    by rw [eq,coeff_mul_add_eq_of_natDegree_le hp hq,he,hd,one_mul,Nat.cast_sub h]⟩

theorem head (i j : ℕ) :
    (K i j).natDegree ≤ i+j ∧ diag K i j = (i:ℂ)-j := by
  unfold Step61.Auxiliary.diag K
  split_ifs with hij
  · rw [natDegree_neg,coeff_neg,show (i:ℂ)-j = -((j:ℂ)-i) by ring,neg_inj]
    exact shift_head hij
  rw [add_comm]
  exact shift_head (le_of_not_ge hij)

theorem skew : Skew (diag K) where
  flip i j := by rw [(head _ _).2,(head _ _).2,neg_sub]
  zero i j := by rw [(head _ _).2,sub_eq_zero,Nat.cast_inj]

theorem general_rat {n : ℕ} (h : p ≤ n) :
    Module.Finite (Step37.WeightedMap.ring (@system p (2*n-p+1) K))
      (MvPolynomial (Idx p (2*n-p+1)) ℂ) ∧
      Step37.WeightedMap.General (@system p (2*n-p+1) K) (Angle.dimension n p) :=
  general_count _ h skew

theorem powers_eval {v w y : ℂ} (hs : s.eval y = v+w) (ht : t.eval y = v*w) (i : ℕ) :
    (v-w)*(powers i).eval y = y*(v^i - w^i) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [powers]
  | one => simp [powers,mul_comm]
  | more i h₀ h₁ =>
    rw [powers,eval_sub,eval_mul,eval_mul,hs,ht]
    linear_combination (v+w)*h₁ - v*w*h₀

theorem eval_shift {v w y : ℂ} (hs : s.eval y = v+w)
    (ht : t.eval y = v*w) {i j : ℕ} (hi : i ≤ j) :
    (v-w) * (t^i * powers (j-i)).eval y = y*(v^j*w^i-w^j*v^i) := by
  rw [eval_mul,eval_pow,ht,mul_pow]
  have hv := pow_add v (j-i) i
  have hw := pow_add w (j-i) i
  rw [Nat.sub_add_cancel hi] at hv hw
  rw [hv,hw]
  linear_combination v^i*w^i*powers_eval hs ht (j-i)

theorem eval_K {v w y : ℂ} (hs : s.eval y = v+w)
    (ht : t.eval y = v*w) (i j : ℕ) :
    (v-w)*(K i j).eval y = y*(v^i*w^j-w^i*v^j) := by
  by_cases hi : i ≤ j
  · rw [K,ite_eq_left hi,eval_neg,mul_neg,eval_shift hs ht hi]
    ring
  rw [K,ite_eq_right hi]
  exact eval_shift hs ht (le_of_not_ge hi)

private theorem pair_part {v w y : ℂ} (hs : s.eval y = v+w)
    (ht : t.eval y = v*w) (x : Idx p b → ℂ) (i j : ℕ) :
    (v-w) * (part 0 K x i j).eval y =
      y * ((second (diag K) x).coeff i*v^i) * ((first x).coeff j*w^j) -
      y * ((second (diag K) x).coeff i*w^i) * ((first x).coeff j*v^j) := by
  simp only [part,Pi.zero_apply,mul_zero,zero_add,eval_mul,eval_C]
  linear_combination (second (diag K) x).coeff i*(first x).coeff j * eval_K hs ht i j

private theorem sep_sum (M N : ℕ) (c : ℂ) (u v : Seq) :
    ∑ i ∈ range M, ∑ j ∈ range N, c*u i * v j =
      c * (∑ i ∈ range M, u i) * ∑ j ∈ range N, v j := by
  simp only [mul_sum,sum_mul]
  rw [sum_comm]

theorem full_eval {v w y : ℂ} (hs : s.eval y = v+w)
    (ht : t.eval y = v*w) (x : Idx p b → ℂ) :
    (v-w) * (full 0 K x).eval y =
      y*((second (diag K) x).eval v*(first x).eval w -
        (second (diag K) x).eval w*(first x).eval v) := by
  have hz (i j : ℕ) (h : b < i ∨ p < j) :
      (v-w) * (part 0 K x i j).eval y = 0 := by
    rcases h with h|h
    · simp [part,second_high _ x i h]
    · simp [part,first_high x j h]
  simp only [full,eval_finsetSum,mul_sum]
  rw [sum_diagonal p b _ hz]
  let U (z' : ℂ) : Seq := fun i => (first x).coeff i * z'^i
  let V (z' : ℂ) : Seq := fun i => (second (diag K) x).coeff i * z'^i
  simp only [pair_part hs ht x,sum_sub_distrib]
  rw [sep_sum (b+1) (p+1) _ (V v) (U w),sep_sum (b+1) (p+1) _ (V w) (U v)]
  unfold U V
  rw [←first_eval x v le_rfl,←first_eval x w le_rfl,←second_eval,←second_eval]
  ring

theorem constant_zero (x : Idx p b → ℂ) : (full 0 K x).coeff 0 = 0 := by
  have ht (i : ℕ) : (powers i).eval 0 = 0 := by
    induction i using Nat.twoStepInduction with
    | zero => simp [powers]
    | one => simp [powers]
    | more i hi hj => simp [powers,hi,hj]
  rw [coeff_zero_eq_eval_zero,full,eval_finsetSum]
  refine sum_eq_zero fun a _ => ?_
  rw [eval_finsetSum]
  refine sum_eq_zero fun i _ => ?_
  unfold part K
  split <;> simp [ht]

theorem top_one (hp : p < b) (x : Idx p b → ℂ) : (full 0 K x).coeff (p+b) = 1 := by
  have hf (i j : ℕ) : ((0:Kernel) i j).natDegree ≤ i+j := by simp
  have hg (i j : ℕ) := (head i j).1
  rw [full_coeff _ _ hf hg,output,Icc_self,sum_singleton,subTop_diag,top,
    map_sum,sum_eq_single_of_mem b (mem_range.mpr (by omega)),Nat.add_sub_cancel_right]
  · have hn : diag K b p ≠ 0 := fun e => hp.ne' ((skew.zero b p).mp e)
    simp [subTerm,S,P,hp.ne',show ¬b<p by omega,leadS,hn]
  intro i _ hne
  rcases lt_or_gt_of_ne hne with h|h
  · have he : P p b (p+b-i) = 0 := by
      simp [P,show ¬p+b-i<p by omega,show p+b-i ≠ p by omega]
    simp [subTerm,he]
  · have he : P p b i = 0 := by simp [P,show ¬i<p by omega,show i ≠ p by omega]
    have ht : S p b (leadS (diag K) p b) i = 0 := by
      simp [S,show ¬i<b by omega,show i ≠ p by omega,h.ne']
    simp [subTerm,he,ht]

theorem homogeneous (hp : p < b) (x : Idx p b → ℂ)
    (hx : ∀ i, MvPolynomial.eval x (system K i) = 0) :
    full 0 K x = X^(p+b) := by
  have hf (i j : ℕ) : ((0:Kernel) i j).natDegree ≤ i+j := by simp
  have hg (i j : ℕ) := (head i j).1
  ext l
  rw [coeff_X_pow]
  rcases lt_trichotomy l (p+b) with hl|rfl|hl
  · rw [ite_eq_right hl.ne]
    by_cases hz : l = 0
    · rw [hz,constant_zero]
    rw [full_coeff _ _ hf hg]
    simpa only [system,site,eqIndex,Equiv.apply_symm_apply,ite_eq_right hz] using
      hx (finSumFinEquiv.symm ⟨l,hl⟩)
  · rw [ite_eq_left rfl,top_one hp]
  rw [ite_eq_right hl.ne',full_high _ _ hf hg x _ hl]

theorem divided {n : ℕ} (h : p ≤ n) (x : Idx p (2*n-p+1) → ℂ)
    (hx : ∀ i, MvPolynomial.eval x (system K i) = 0) (w : ℂ) :
    let F := second (diag K) x
    F.eval ((w+1/2)^2)*(first x).eval ((w-1/2)^2) -
      F.eval ((w-1/2)^2)*(first x).eval ((w+1/2)^2) = 2*w*(w^2)^(2*n) := by
  by_cases hw : w = 0
  · simp [hw]
  have hs : s.eval (w^2) = (w+1/2)^2 + (w-1/2)^2 := by simp [s];ring
  have ht : t.eval (w^2) = (w+1/2)^2 * (w-1/2)^2 := by simp [t];ring
  have he := full_eval hs ht x
  rw [homogeneous (by omega) x hx,show p+(2*n-p+1) = 2*n+1 by omega,
    eval_pow,eval_X,pow_succ (w^2) (2*n),show (w+1/2)^2-(w-1/2)^2 = 2*w by ring] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hw)
  rw [←he]
  ring

end XXZ.Step65.Det.Isotropic.Rational


