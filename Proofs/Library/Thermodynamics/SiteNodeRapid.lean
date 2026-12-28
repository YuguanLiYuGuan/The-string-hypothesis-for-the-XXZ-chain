import XXZ.PhaseFourSiteNodeGap

/-! Step63_transfer §3.3. Multiply each vertex by r sinh η, with
r=2 exp(-u). All entries become entire functions of r. -/
noncomputable section
open Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step61.Site.Node
open Bethe Step33 Step37
variable {I : Type} [DecidableEq I] {n : ℕ} {z u r : ℂ}

def a (z r : ℂ) := exp z-(r/2)^2*exp (-z)
def h (z r : ℂ) := exp z+(r/2)^2*exp (-z)
def b (z r : ℂ) := a z (r^2/2)

theorem a_value (hr : r=2*exp (-u)) (z : ℂ) : a z r = r*sinh (u+z) := by
  rw [a,hr,sinh,neg_add,exp_add,exp_add,exp_neg u,exp_neg z]
  field_simp

theorem h_value (hr : r=2*exp (-u)) (z : ℂ) : h z r = r*cosh (u+z) := by
  rw [h,hr,cosh,neg_add,exp_add,exp_add,exp_neg u,exp_neg z]
  field_simp

theorem b_value (hr : r=2*exp (-u)) (z : ℂ) : b z r = (r^2/2)*sinh (2*u+z) := by
  apply a_value
  rw [hr,show -(2*u) = -u+ -u by ring,exp_add]
  ring

def gate (i j : I) (z r : ℂ) (w : SpinAmplitudes I) : SpinAmplitudes I :=
  fun x => if x i = x j then a z r * w x else a 0 r*w x + r*sinh z*swapSpin i j w x

def row (i : I) (z : ℂ) : List I → ℂ → SpinAmplitudes I → SpinAmplitudes I
  | [], _, w => w
  | j::l,r,w => gate i j z r (row i z l r (gate i j z r w))

def indices (n : ℕ) := (List.ofFn (id : Fin (2*n) → Fin (2*n))).map some

def tr (n : ℕ) (z r : ℂ) : FcMat n := fun i j =>
  partialTrace (row none z (indices n) r) (basisAmplitude j) (sectorBits i)

theorem gate_value (hr : r=2*exp (-u)) (hs : sinh z ≠ 0) (i j : I) (c : ℂ)
    (w : SpinAmplitudes I) :
    gate i j z r (c • w) = (r*sinh z*c) • localR i j z u w := by
  funext x
  simp only [gate,localR,Pi.smul_apply,smul_eq_mul,swapSpin,a_value hr,add_zero]
  split <;> field_simp

theorem row_value (hr : r=2*exp (-u)) (hs : sinh z ≠ 0) (i : I) (l : List I) (c : ℂ)
    (w : SpinAmplitudes I) :
    row i z l r (c • w) = ((r*sinh z)^(2*l.length)*c) • spinRow i z l u w := by
  induction l generalizing c w with
  | nil => simp [row,spinRow]
  | cons j l ih =>
    rw [row,gate_value hr hs,ih,gate_value hr hs,spinRow,List.length_cons,Nat.mul_succ,pow_add]
    congr 1
    ring

theorem tr_value (n : ℕ) (hr : r=2*exp (-u)) (hs : sinh z ≠ 0) :
    tr n z r = (r*sinh z)^(2*(2*n)) • inhomogeneousSectorTransfer (2*n) n z 0 u := by
  have he := row_value hr hs none (indices n) 1
  simp only [one_smul,mul_one,indices,List.length_map,List.length_ofFn] at he
  have h0 : (Option.elim' 0 (0 : Fin (2*n) → ℂ)) = 0 := by funext i; cases i <;> rfl
  ext i j
  simp only [tr,indices,partialTrace,he,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,
    inhomogeneousSectorTransfer,h0,inhomogeneousSpinRow_zero,mul_add]

theorem gate_diff (i j : I) (z : ℂ) (w : ℂ → SpinAmplitudes I)
    (hw : ∀ x, Differentiable ℂ (fun r => w r x)) (x : I → Bool) :
    Differentiable ℂ (fun r => gate i j z r (w r) x) := by
  by_cases he : x i = x j
  · simp only [gate,ite_eq_left he,a];fun_prop
  simp only [gate,ite_eq_right he,a,swapSpin];fun_prop

theorem row_diff (i : I) (z : ℂ) (l : List I) (w : ℂ → SpinAmplitudes I)
    (hw : ∀ x, Differentiable ℂ (fun r => w r x)) (x : I → Bool) :
    Differentiable ℂ (fun r => row i z l r (w r) x) := by
  induction l generalizing w x with
  | nil => exact hw x
  | cons j l ih =>
    exact gate_diff i j z (fun r => row i z l r (gate i j z r (w r)))
      (ih _ (gate_diff i j z w hw)) x

theorem tr_diff (z : ℂ) (s t : Word n) : Differentiable ℂ (fun r => tr n z r s t) := by
  have hh (b : Bool) := row_diff none z (indices n) (fun _ => auxKet b (basisAmplitude t))
    (fun _ => differentiable_const _) (addAux b (sectorBits s))
  exact (hh false).add (hh true)

end XXZ.Step61.Site.Node
end

noncomputable section
open Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step61.Site.Node
open Bethe Step33 Step37
variable {I : Type} [DecidableEq I] {n : ℕ} {z r : ℂ}

theorem exp_bound (hz : |z.re| ≤ 1) : ‖exp z‖ ≤ 3 := by
  rw [norm_exp]
  exact (Real.exp_le_exp.mpr (le_trans (le_abs_self _) hz)).trans Real.exp_one_lt_three.le

theorem sinh_bound (hz : |z.re| ≤ 1) : ‖sinh z‖ ≤ 3 := by
  rw [sinh,norm_div,norm_ofNat]
  linarith [norm_sub_le (exp z) (exp (-z)),exp_bound hz,exp_bound (z:=-z) (by simpa using hz)]

theorem a_bound (hz : |z.re| ≤ 1) (hr : ‖r‖ ≤ 1) : ‖a z r‖ ≤ 6 ∧ ‖h z r‖ ≤ 6 := by
  have he : ‖(r/2)^2*exp (-z)‖ ≤ 3 := by
    rw [norm_mul,norm_pow]
    have hp : ‖r/2‖ ≤ 1 := by rw [norm_div,norm_ofNat];linarith
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp)).trans
      (exp_bound (by simpa using hz))
  have hh := add_le_add (exp_bound hz) he
  exact ⟨(norm_sub_le _ _).trans (by linarith),(norm_add_le _ _).trans (by linarith)⟩

theorem gate_bound (hz : |z.re| ≤ 1) (hr : ‖r‖ ≤ 1) (i j : I) {B : ℝ} (hb : 0 ≤ B)
    {w : SpinAmplitudes I} (hw : ∀ x, ‖w x‖ ≤ B) (x : I → Bool) :
    ‖gate i j z r w x‖ ≤ 10*B := by
  rw [gate]
  split
  · rw [norm_mul]
    exact mul_le_mul ((a_bound hz hr).1.trans (by norm_num)) (hw x) (norm_nonneg _) (by norm_num)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul]
  have he := mul_le_mul (a_bound (z:=0) (by simp) hr).1 (hw x) (norm_nonneg _) (by norm_num)
  have hh := mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hr).trans (sinh_bound hz))
    (hw (x ∘ Equiv.swap i j)) (norm_nonneg _) (by norm_num)
  unfold swapSpin
  linarith

theorem row_bound (hz : |z.re| ≤ 1) (hr : ‖r‖ ≤ 1) (i : I) (l : List I)
    {B : ℝ} (hb : 0 ≤ B) {w : SpinAmplitudes I} (hw : ∀ x, ‖w x‖ ≤ B) (x : I → Bool) :
    ‖row i z l r w x‖ ≤ 10^(2*l.length)*B := by
  induction l generalizing B w x with
  | nil => simpa [row] using hw x
  | cons j l ih =>
    rw [row]
    apply (gate_bound hz hr i j (by positivity)
      (ih (B:=10*B) (by positivity) (gate_bound hz hr i j hb hw)) x).trans
    rw [List.length_cons,Nat.mul_succ,pow_add]
    exact le_of_eq (by ring)

theorem tr_bound (hz : |z.re| ≤ 1) (hr : ‖r‖ ≤ 1) (s t : Word n) :
    ‖tr n z r s t‖ ≤ 2*10^(2*(2*n)) := by
  have hh (b : Bool) := row_bound hz hr none (indices n) (B:=1) (by norm_num)
    (w:=auxKet b (basisAmplitude t)) (fun x => by simp only [auxKet,basisAmplitude];split_ifs <;> simp)
    (addAux b (sectorBits s))
  simp only [mul_one,indices,List.length_map,List.length_ofFn] at hh
  apply (norm_add_le _ _).trans
  exact (add_le_add (hh false) (hh true)).trans_eq (by ring)

end XXZ.Step61.Site.Node
end

/-! The two matrix equations used in the triangular recovery on
the circle about the node. No division by a Baxter value. -/
noncomputable section
open Complex Matrix Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Node
open Bethe Step33 Step37 Step37.FcWronskian Step60.Fusion Site.Fusion
variable {n : ℕ} {η u : ℂ} {P : Formula n} {θ : FcSite n}

theorem baxter (hP : UnscaledRead P) (he : Eligible P η θ) (u : ℂ) :
    normDen n η u • (inhomogeneousSectorTransfer (2*n) n η θ u * Qmat P u 1 η θ) =
      numeratorA θ η u • Qmat P u 0 η θ + numeratorD θ η u • Qmat P u 2 η θ := by
  have ha : Coefficient η θ (fun z φ => numeratorA φ z u) :=
    (Coefficient.fixed θ (fun z => 2*sinh (u+z)*cosh u) (fun _ => by fun_prop)).mul
      (Coefficient.site θ (fun z => u+z) (fun _ => by fun_prop))
  have hd : Coefficient η θ (fun z φ => numeratorD φ z u) :=
    (Coefficient.fixed θ (fun z => 2*sinh u*cosh (u+z)) (fun _ => by fun_prop)).mul
      (Coefficient.site θ (fun _ => u) (fun _ => analyticAt_const))
  have hb := Coefficient.fixed (η:=η) θ (fun z => normDen n z u) (fun _ => by unfold normDen;fun_prop)
  have H := (Realized.moving he.1 θ u 0).mul (Realized.qmat hP he u 1)
  have E := (H.scale hb).sub (((Realized.qmat hP he u 0).scale ha).add
    ((Realized.qmat hP he u 2).scale hd))
  have h := E.zero (by
    intro r _ φ x τ hx _
    rw [sub_eq_zero,Fusion.shift_zero,←mul_assoc,mul_comm (normDen n _ _)]
    simp only [q,xi,shift_succ,Fusion.shift_zero,
      show u+(r:ℂ)-r/2=u+r/2 by ring,show u+(r:ℂ)+r-r/2=u+3*r/2 by ring]
    exact hx.2 u)
  rwa [Fusion.shift_zero,sub_eq_zero] at h

theorem wronskian (hP : UnscaledRead P) (he : Eligible P η θ) (hu : 0 < u.re) :
    cosh u • (Tmat P u 1 η θ * Qmat P u 0 η θ - Qmat P u 1 η θ * Tmat P u 0 η θ) =
      (2*sinh η*sinh u) • (sitePower θ u • (1 : FcMat n) - Qmat P u 1 η θ * Qmat P u 0 η θ) := by
  let A := Realized.qmat hP he u
  let C := Realized.tmat hP he u
  have hh := Coefficient.fixed (η:=η) θ (fun _ => cosh u) (fun _ => analyticAt_const)
  have ha := Coefficient.fixed (η:=η) θ (fun z => 2*sinh z*sinh u) (fun _ => by fun_prop)
  have hs := (Realized.one η θ).scale (Coefficient.site θ (fun _ => u) (fun _ => analyticAt_const))
  have E := ((((C 1).mul (A 0)).sub ((A 1).mul (C 0))).scale hh).sub
    ((hs.sub ((A 1).mul (A 0))).scale ha)
  apply sub_eq_zero.mp (E.zero ?_)
  intro r hr φ x τ hx _
  have h := station (sinh_right (by simpa using hr : 0 < (r:ℂ).re)) hu hx
  simp only [q,t,xi,shift_succ,Fusion.shift_zero,mul_one,show u+(r:ℂ)-r/2=u+r/2 by ring]
  rw [Fusion.weight] at h
  field_simp [cosh_right hu] at h
  rw [show (2*u-(r:ℂ))/2=u-r/2 by ring,show (2*u+(r:ℂ))/2=u+r/2 by ring] at h
  linear_combination h

end XXZ.Step61.Site.Node
end

/-! Normalize a truncated polynomial by the same power at infinity
as the highest monomial. -/
noncomputable section
open Complex Matrix Filter Finset Polynomial
open scoped Topology
namespace XXZ.Step61.Site.Node
open Step33 Step37 Step37.FcWronskian Step60.Fusion Site.Fusion
variable {n : ℕ} {c r u : ℂ}

def sequence (b : ℂ) (B : Fin n → FcMat n) (k : ℕ) : FcMat n :=
  if hk : k < n then B ⟨k,hk⟩ else b • 1

def L (U : ℕ → FcMat n) (c r : ℂ) : ℕ → FcMat n
  | 0 => U 0
  | j+1 => r^2 • L U c r j + a c r ^ (2*(j+1)) • U (j+1)

theorem L_zero (U : ℕ → FcMat n) (c : ℂ) (j : ℕ) :
    L U c 0 j = exp c ^ (2*j) • U j := by
  cases j <;> simp [L,a]

theorem L_diff (U : ℕ → FcMat n) (c : ℂ) (j : ℕ) (s t : Word n) :
    Differentiable ℂ (fun r => L U c r j s t) := by
  induction j with
  | zero => exact differentiable_const _
  | succ j ih =>
    simp only [L,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,a]
    fun_prop

theorem L_sum (hr : r = 2*exp (-u)) (U : ℕ → FcMat n) (c : ℂ) (j : ℕ) :
    L U c r j = r^(2*j) • ∑ k ∈ range (j+1), s (u+c)^k • U k := by
  induction j with
  | zero => simp [L]
  | succ j ih =>
    rw [L,ih,a_value hr,smul_smul]
    conv_rhs => rw [sum_range_succ,smul_add,smul_smul]
    rw [←pow_add,show 2+2*j=2*(j+1) by omega,mul_pow,pow_mul (sinh _),s]

theorem L_eval (hr : r=2*exp (-u)) (c b : ℂ) (B : Fin n → FcMat n) :
    L (sequence b B) c r n = r^(2*n) • evaluate n n b B (s (u+c)) := by
  rw [L_sum hr]
  apply congrArg (fun A : FcMat n => r^(2*n) • A)
  ext i j
  rw [←entry_eval,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (entry_degree _ _ _ i j)),
    Matrix.sum_apply]
  apply sum_congr rfl
  intro k hk
  rw [Matrix.smul_apply,smul_eq_mul,mul_comm,entry]
  rcases (Nat.le_of_lt_succ (mem_range.mp hk)).eq_or_lt with h|h
  · subst k
    rw [input_top,sequence,dite_eq_right (lt_irrefl n)]
  rw [input_low _ _ _ (⟨k,h⟩ : Fin n),sequence,dite_eq_left h]

end XXZ.Step61.Site.Node
end

/-! On the circle |r|=1, the normalized low degrees on the left
are controlled by the already known high degrees on the right. -/
noncomputable section
open Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step61.Site.Node
open Step33 Step37 Step37.FcWronskian Step60.Fusion Site.Fusion
variable {n : ℕ} {z u r : ℂ}

def Qop (z r : ℂ) (U : ℕ → FcMat n) (j : ℕ) : FcMat n :=
  b z r • (tr n z r * L U (z/2) r j) -
    (a z r*h 0 r*a z r^(2*(2*n))) • L U (-(z/2)) r j -
    (a 0 r*h z r*a 0 r^(2*(2*n))) • L U (3*z/2) r j

def Top (z r : ℂ) (U V : ℕ → FcMat n) (j : ℕ) : FcMat n :=
  h 0 r • (L V (z/2) r j * L U (-(z/2)) r n - L U (z/2) r n * L V (-(z/2)) r j)

def constant (z r : ℂ) (U : ℕ → FcMat n) : FcMat n :=
  (2*sinh z*a 0 r) • (a 0 r ^ (2*(2*n)) • (1 : FcMat n) -
    L U (z/2) r n * L U (-(z/2)) r n)

def first (P : Formula n) (z : ℂ) := sequence 1 (recovered P (z,0) ∘ Sum.inl)
def second (P : Formula n) (z : ℂ) := sequence 0 (recovered P (z,0) ∘ Sum.inr)

theorem Qop_diff (z : ℂ) (U : ℕ → FcMat n) (j : ℕ) (i k : Word n) :
    Differentiable ℂ (fun r => Qop z r U j i k) := by
  simp only [Qop,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,a,h,b]
  have h₁ := tr_diff (n:=n)
  have h₂ := L_diff (n:=n)
  fun_prop

theorem Top_diff (z : ℂ) (U V : ℕ → FcMat n) (j : ℕ) (i k : Word n) :
    Differentiable ℂ (fun r => Top z r U V j i k) := by
  simp only [Top,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,h]
  have h₁ := L_diff (n:=n)
  fun_prop

theorem site_zero (n : ℕ) (u : ℂ) :
    sitePower (n:=n) 0 u = sinh u ^ (2*(2*n)) := by simp [sitePower,s,pow_mul]

set_option maxHeartbeats 850000 in
theorem Qop_eq {P : Formula n} (hP : UnscaledRead P) (he : Eligible P z 0)
    (hr : r=2*exp (-u)) : Qop z r (first P z) n = 0 := by
  have H := baxter hP he u
  simp only [Qmat,xi,shift_succ,Fusion.shift_zero,normDen,numeratorA,numeratorD,site_zero,
    show u+z-z/2=u+z/2 by ring,show u+z+z-z/2=u+3*z/2 by ring] at H
  rw [Qop,first,tr_value n hr he.1,L_eval hr,L_eval hr,L_eval hr,
    b_value hr,a_value hr,h_value hr,h_value hr,a_value hr,add_zero u,←sub_eq_add_neg u]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h0 := congrArg (fun A : FcMat n => (r^2/2 * r^(2*(2*n))*r^(2*n)) • A) H
  simp only [smul_add,smul_smul] at h0
  rw [sub_sub,sub_eq_zero]
  rw [show r^2/2*sinh (2*u+z)*(r^(2*n)*(r*sinh z)^(2*(2*n))) =
      r^2/2*r^(2*(2*n))*r^(2*n)*(sinh (2*u+z)*sinh z^(2*(2*n))) by rw [mul_pow];ring,
    show r*sinh (u+z)*(r*cosh u)*(r*sinh (u+z))^(2*(2*n))*r^(2*n) =
      r^2/2*r^(2*(2*n))*r^(2*n)*(2*sinh (u+z)*cosh u*sinh (u+z)^(2*(2*n))) by rw [mul_pow];ring,
    show r*sinh u*(r*cosh (u+z))*(r*sinh u)^(2*(2*n))*r^(2*n) =
      r^2/2*r^(2*(2*n))*r^(2*n)*(2*sinh u*cosh (u+z)*sinh u^(2*(2*n))) by rw [mul_pow];ring]
  exact h0

set_option maxHeartbeats 850000 in
theorem Top_eq {P : Formula n} (hP : UnscaledRead P) (he : Eligible P z 0)
    (hu : 0 < u.re) (hr : r=2*exp (-u)) : Top z r (first P z) (second P z) n = constant z r (first P z) := by
  have H := wronskian hP he hu
  simp only [Qmat,Tmat,xi,shift_succ,Fusion.shift_zero,site_zero,show u+z-z/2=u+z/2 by ring] at H
  simp only [Top,constant,first,second,L_eval hr,a_value hr,h_value hr,add_zero,←sub_eq_add_neg,
    Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_smul]
  have h0 := congrArg (fun A : FcMat n => (r*r^(2*(2*n))) • A) H
  simp only [smul_sub,smul_smul] at h0
  have hr₂ : r^(2*(2*n)) = r^(2*n)*r^(2*n) := by rw [←pow_add,two_mul (2*n)]
  rw [show r*cosh u*(r^(2*n)*r^(2*n))= r*r^(2*(2*n))*cosh u by rw [hr₂];ring,
    show 2*sinh z*(r*sinh u)*(r*sinh u)^(2*(2*n)) =
      r*r^(2*(2*n))*(2*sinh z*sinh u*sinh u^(2*(2*n))) by rw [mul_pow];ring,
    show 2*sinh z*(r*sinh u)*(r^(2*n)*r^(2*n)) =
      r*r^(2*(2*n))*(2*sinh z*sinh u) by rw [hr₂];ring]
  exact h0

end XXZ.Step61.Site.Node
end

/-! The coefficient at infinity of the full Baxter equation first
fixes the leading transfer coefficient. The two pivot values for
every lower degree now follow by scalar algebra. -/
noncomputable section
open Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step61.Site.Node
open Step33 Step37 Step37.FcWronskian
variable {n : ℕ} {z r : ℂ} {P : Formula n}

theorem parameter (hr : r ≠ 0) : r=2*exp (-(-log (r/2))) := by
  rw [neg_neg,exp_log (div_ne_zero hr two_ne_zero)]
  ring

theorem Qop_full (hP : UnscaledRead P) (he : Eligible P z 0) (r : ℂ) :
    Qop z r (first P z) n = 0 := by
  by_cases hr : r=0
  · subst r
    ext i j
    have hc := (Qop_diff z (first P z) n i j).continuous.continuousAt (x:=0)
    exact tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ)))
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [Qop_eq hP he (parameter hy)]))
  exact Qop_eq hP he (parameter hr)

theorem Top_full (hP : UnscaledRead P) (he : Eligible P z 0) (hr : ‖r‖=1) :
    Top z r (first P z) (second P z) n = constant z r (first P z) := by
  apply Top_eq hP he _ (parameter (norm_ne_zero_iff.mp (by rw [hr];exact one_ne_zero)))
  rw [neg_re,neg_pos,log_re,norm_div,hr,norm_ofNat]
  exact Real.log_neg (by norm_num) (by norm_num)

theorem first_top (P : Formula n) (z : ℂ) : first P z n = 1 := by simp [first,sequence]
theorem second_top (P : Formula n) (z : ℂ) : second P z n = 0 := by simp [second,sequence]

theorem exp_pos_shift (z : ℂ) (j : ℕ) : exp (z/2) ^ (2*j)= exp z ^ j := by
  rw [pow_mul,←exp_nat_mul];push_cast;rw [show 2*(z/2)=z by ring]

theorem exp_neg_shift (z : ℂ) (j : ℕ) : exp (-(z/2)) ^ (2*j)= (exp z ^ j)⁻¹ := by
  rw [exp_neg,inv_pow,exp_pos_shift]

theorem exp_far_shift (z : ℂ) (j : ℕ) : exp (3*z/2) ^ (2*j)= (exp z ^ j)^3 := by
  rw [exp_pos_shift (3*z),show 3*z=z+z+z by ring,exp_add,exp_add,mul_pow,mul_pow]
  ring

theorem Qop_zero (z : ℂ) (U : ℕ → FcMat n) (j : ℕ) :
    Qop z 0 U j =
      (exp z * exp z^j) • (tr n z 0 * U j) -
      (exp z * (exp z ^ n)^4 * (exp z ^ j)⁻¹) • U j -
      (exp z * (exp z ^ j)^3) • U j := by
  have hb : b z 0 = exp z := by simp [b,a]
  have ha (z : ℂ) : a z 0 = exp z := by simp [a]
  have hh (z : ℂ) : h z 0 = exp z := by simp [h]
  simp only [Qop,L_zero,hb,ha,hh,exp_zero,one_pow,one_mul,mul_one,exp_pos_shift z,exp_neg_shift,
    exp_far_shift,Matrix.mul_smul,smul_smul,show exp z^(2*(2*n))=(exp z^n)^4 by rw [←pow_mul];congr 1;omega]

theorem tr_zero (hP : UnscaledRead P) (he : Eligible P z 0) :
    tr n z 0 = (2*(exp z ^ n)^2) • (1 : FcMat n) := by
  have H := Qop_full hP he 0
  rw [Qop_zero,first_top,mul_one,sub_sub,sub_eq_zero,←add_smul] at H
  apply smul_right_injective (FcMat n) (mul_ne_zero (exp_ne_zero z) (pow_ne_zero n (exp_ne_zero z)))
  dsimp only
  rw [H,smul_smul]
  congr 1
  field_simp
  ring

theorem Qop_pivot (hP : UnscaledRead P) (he : Eligible P z 0) (j : ℕ) (hj : j < n) :
    Qop z 0 (first P z) j =
      (-(exp z * (exp z ^ n)^2 * exp z^j) * (2*sinh ((n-j:ℕ)*z))^2) • first P z j := by
  rw [Qop_zero,tr_zero hP he,Matrix.smul_mul,one_mul,smul_smul,←sub_smul,←sub_smul,two_sinh,
    exp_neg,exp_nat_mul]
  congr 1
  have hh : exp z ^ n = exp z^(n-j) * exp z^j := by rw [←pow_add,Nat.sub_add_cancel hj.le]
  rw [hh]
  field_simp
  ring

theorem Top_pivot (P : Formula n) (z : ℂ) (j : ℕ) (hj : j < n) :
    Top z 0 (first P z) (second P z) j =
      (-(2*sinh ((n-j:ℕ)*z))) • second P z j := by
  have hh : h 0 0 = 1 := by simp [h]
  rw [Top,hh,one_smul]
  simp only [L_zero,first_top,exp_pos_shift,exp_neg_shift,Matrix.smul_mul,
    Matrix.mul_smul,one_mul,mul_one,smul_smul,←sub_smul]
  rw [two_sinh,exp_neg,exp_nat_mul]
  congr 1
  have hu : exp z ^ n = exp z^(n-j) * exp z^j := by rw [←pow_add,Nat.sub_add_cancel hj.le]
  rw [hu]
  field_simp
  ring

end XXZ.Step61.Site.Node
end


