import XXZ.PhaseFourSiteFusionSplit

/-! Crossing unitarity for the auxiliary spaces. Combine adjacent
values of the old auxiliary index before taking the trace. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Fusion.Spin
open Bethe Zhou

variable {I : Type} {M k : ℕ}

def load (k : ℕ) (w : Bool → SpinAmplitudes I) : Space I := fun a => slot k (w a)
def cross (M : ℕ) (η u : ℂ) := b η u M * b η u (2*M+1)

theorem S_at (η u : ℂ) (M k : ℕ) :
    S η (2*u+M*η) k = b η u (M+k) := by
  rw [S,b,Nat.cast_add,add_mul,add_assoc]

theorem det (η v : ℂ) (k l : ℕ) :
    S η v k * S η v l - p η k * p η l = sinh v * S η v (k+l) := by
  have hh := difference (v+k*η) v (l*η)
  rw [show v+k*η-v=k*η by ring] at hh
  unfold S p
  rw [Nat.cast_add,add_mul,←add_assoc v]
  linear_combination hh

theorem det_cross (η u : ℂ) (hk : k ≤ M) :
    b η u (M+1+k) * b η u (2*M-k) - p η (k+1) * p η (M-k) = cross M η u := by
  have hh := det η (2*u+M*η) (k+1) (M-k)
  rw [S_at,S_at,S_at,show M+(k+1)=M+1+k by omega,show M+(M-k)=2*M-k by omega,
    show M+(k+1+(M-k))=2*M+1 by omega] at hh
  exact hh

def X (M : ℕ) (η u : ℂ) (w : Bool → SpinAmplitudes I) (k : ℕ) :=
  bridge M η (2*u+M*η) (load k w)

theorem X_up (η u : ℂ) (w : Bool → SpinAmplitudes I) (hk : k ≤ M) :
    X M η u w k false =
      b η u (2*M-k) • slot k (w false) + p η (k+1) • slot (k+1) (w true) := by
  funext l x
  simp only [X,bridge,load,Bool.false_eq_true,ite_false,slot,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul,S_at]
  by_cases h : l=k
  · subst l
    rw [show M+(M-k)=2*M-k by omega]
    cases k with
    | zero => simp [p_zero]
    | succ k => simp
  by_cases e : l=k+1
  · subst l
    simp
  by_cases hz : l=0
  · subst l
    simp [h,p_zero]
  simp [h,e,show l-1≠k by omega]

theorem X_down (η u : ℂ) (w : Bool → SpinAmplitudes I) (M k : ℕ) :
    X M η u w (k+1) true =
      b η u (M+1+k) • slot (k+1) (w true) + p η (M-k) • slot k (w false) := by
  funext l x
  simp only [X,bridge,load,ite_true,slot,Pi.smul_apply,Pi.add_apply,smul_eq_mul,S_at]
  by_cases h : l=k+1
  · subst l
    simp [show M+(k+1)=M+1+k by omega]
  by_cases e : l=k
  · subst l
    simp
  simp [h,e]

theorem X_zero (η u : ℂ) (w : Bool → SpinAmplitudes I) (M : ℕ) :
    X M η u w 0 true = b η u M • slot 0 (w true) := by
  funext l x
  by_cases h : l=0 <;> simp [X,bridge,load,slot,S_at,h]

theorem X_outside (η u : ℂ) (w : Bool → SpinAmplitudes I) (M : ℕ) :
    Agree M (X M η u w (M+1) true) 0 := by
  intro j hj x
  rw [X_down]
  simp [p_zero,slot,show j ≠ M+1 by omega]

theorem X_first (η u : ℂ) (w : Bool → SpinAmplitudes I) (hk : k ≤ M) :
    b η u (M+1+k) • X M η u w k false - p η (k+1) • X M η u w (k+1) true =
      cross M η u • slot k (w false) := by
  rw [X_up _ _ _ hk,X_down,←det_cross η u hk]
  funext l x
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem X_second (η u : ℂ) (w : Bool → SpinAmplitudes I) (hk : k ≤ M) :
    b η u (2*M-k) • X M η u w (k+1) true - p η (M-k) • X M η u w k false =
      cross M η u • slot (k+1) (w true) := by
  rw [X_up _ _ _ hk,X_down,←det_cross η u hk]
  funext l x
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

end XXZ.Step61.Site.Fusion.Spin
end

/-! Contract the crossing pair after the old double row has
acted. The off-diagonal terms from consecutive indices cancel
by the two-by-two identities X_first and X_second. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Fusion.Spin
open Bethe Zhou

variable {I : Type} [DecidableEq I]

def partialEntry (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I) (w : Bool → SpinAmplitudes I)
    (x : I → Bool) (s : Bool) (k : ℕ) :=
  atRight M η u (oldRow M η u θ a (X M η u w k)) s k x

theorem contract_first (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I)
    (w : Bool → SpinAmplitudes I) (x : I → Bool) :
    ∑ k ∈ range (M+1), partialEntry M η u θ a w x false k =
      cross M η u * traced M η u θ a (w false) x := by
  let T := rowMap M η u θ a
  let D := rightD (cshift η u) M
  let F k := b η u (M+1+k) * (D k * T (X M η u w k false) k x)
  let G k := p η k * (D (k-1) * T (X M η u w k true) (k-1) x)
  have hG : G (M+1) = 0 := by
    have he : T (X M η u w (M+1) true) M x = T 0 M x :=
      row_agree M η u θ a _ _ (X_outside η u w M) M le_rfl x
    simp [G,he]
  have h0 : G 0 = 0 := by simp [G,p_zero]
  have hs : ∑ k ∈ range (M+1), G k = ∑ k ∈ range (M+1), G (k+1) := by
    have hh := (sum_range_succ G (M+1)).symm.trans (sum_range_succ' G (M+1))
    simpa only [h0,hG,add_zero] using hh
  change (∑ k ∈ range (M+1), (F k - G k)) = _
  rw [sum_sub_distrib,hs,←sum_sub_distrib,traced,mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  have hl := Nat.le_of_lt_succ (mem_range.mp hk)
  have hh := congrArg T (X_first η u w hl)
  rw [map_sub,map_smul,map_smul,map_smul] at hh
  have he := congrFun (congrFun hh k) x
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at he
  change F k - G (k+1) = cross M η u * (D k * T (slot k (w false)) k x)
  unfold F G
  rw [Nat.add_sub_cancel]
  linear_combination D k * he

theorem contract_second (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I)
    (w : Bool → SpinAmplitudes I) (x : I → Bool) :
    ∑ k ∈ range (M+1), partialEntry M η u θ a w x true k =
      cross M η u * traced M η u θ a (w true) x := by
  let T := rowMap M η u θ a
  let D := rightD (cshift η u) M
  let F k := b η u (M+1+(M-k)) * (D k * T (X M η u w k true) k x)
  let G k := p η (M-k) * (D (k+1) * T (X M η u w k false) (k+1) x)
  let V k := D k * T (slot k (w true)) k x
  have hm : G M = 0 := by simp [G,p_zero]
  have h0 : F 0 = cross M η u * V 0 := by
    unfold F V cross
    rw [Nat.sub_zero,X_zero,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
      show M+1+M=2*M+1 by omega]
    ring
  change (∑ k ∈ range (M+1), (F k - G k)) = cross M η u * ∑ k ∈ range (M+1), V k
  rw [sum_sub_distrib,sum_range_succ' F M,sum_range_succ G M,sum_range_succ' V M,hm,h0]
  have hs : ∑ k ∈ range M, (F (k+1) - G k) = cross M η u * ∑ k ∈ range M, V (k+1) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro k hk
    have hl := mem_range.mp hk
    have hh := congrArg T (X_second η u w hl.le)
    rw [map_sub,map_smul,map_smul,map_smul] at hh
    have he := congrFun (congrFun hh (k+1)) x
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at he
    unfold F G V
    rw [show M+1+(M-(k+1))=2*M-k by omega]
    linear_combination D (k+1) * he
  rw [sum_sub_distrib] at hs
  linear_combination hs

end XXZ.Step61.Site.Fusion.Spin
end

/-! The newly appended spin gives the original, ordered physical
transfer matrix, including the normalization by sinh η. -/
noncomputable section
open Complex Finset Function
namespace XXZ.Step61.Site.Fusion.Spin
open Bethe

variable {I : Type} [DecidableEq I] {η : ℂ}

def lift (k : ℕ) (f : Aux I) : Space I := load k (fun a => f a.toNat)

theorem lift_step (η v : ℂ) (k : ℕ) (i : I) (f : Aux I) :
    fresh η v i (lift k f) = lift k (gate 1 η v i f) := by
  funext a l x
  by_cases h : l=k
  · cases a <;> cases e : x i <;> simp [lift,load,slot,h,fresh,gate,e]
  simp [lift,load,slot,h,fresh]

theorem lift_pass (η : ℂ) (v : I → ℂ) (k : ℕ) (a : List I) (f : Aux I) :
    freshPass η v a (lift k f) = lift k (pass 1 η v a f) := by
  induction a with
  | nil => rfl
  | cons i a ih => rw [freshPass,ih,lift_step,pass]

omit [DecidableEq I] in
theorem lift_basis (b : Bool) (k : ℕ) (w : SpinAmplitudes I) :
    lift k (slot b.toNat w) = basis b k w := by
  funext a l x
  cases a <;> cases b <;> simp [basis,lift,load,slot]

def output (η u : ℂ) (θ : I → ℂ) (a : List I) (w : SpinAmplitudes I) (b s : Bool) :=
  sinh η ^ (2*a.length) • rowEntry η θ a u s b w

theorem inserted (hs : sinh η ≠ 0) (u : ℂ) (θ : I → ℂ) (a : List I)
    (w : SpinAmplitudes I) (b : Bool) (k : ℕ) :
    newRow η u θ a (basis b k w) = load k (output η u θ a w b) := by
  have hh : Pair 1 (slot b.toNat w) (auxKet b w) := by
    intro s x
    cases s <;> cases b <;> simp [slot,auxKet,addAux,comp_def]
  rw [newRow,←lift_basis,lift_pass,lift_pass,lift]
  apply congrArg (load k)
  funext s x
  simpa only [output,Pi.smul_apply,smul_eq_mul,rowEntry_apply,mul_one] using
    hh.both hs u θ a s x

theorem contract (M : ℕ) (hs : sinh η ≠ 0) (u : ℂ) (θ : I → ℂ) (a : List I)
    (w : SpinAmplitudes I) (x : I → Bool) :
    total M η u θ a w x =
      (cross M η u * sinh η ^ (2*a.length)) *
        traced M η u θ a (rowTrace η θ a (shift η u M) w) x := by
  let v := shift η u M
  let W := output η v θ a w
  let T := traceMap M η u θ a
  have hv (b : Bool) (k : ℕ) :
      value M η u θ a w x b k = partialEntry M η u θ a (W b) x b k := by
    rw [value,product,inserted hs]
    rfl
  have hw : W false false + W true true = sinh η ^ (2*a.length) • rowTrace η θ a v w := by
    simp only [W,output,rowTrace,LinearMap.add_apply,smul_add]
  rw [total]
  simp only [hv]
  rw [contract_first,contract_second]
  change cross M η u * T (W false false) x + cross M η u * T (W true true) x =
    cross M η u * sinh η ^ (2*a.length) * T (rowTrace η θ a v w) x
  rw [←mul_add,←Pi.add_apply,←map_add,hw,map_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]

end XXZ.Step61.Site.Fusion.Spin
end

/-! The double-row identity restricted to the half-filled sector.
The common factor of the two passes through all sites is precisely
the value of the site polynomial. -/
noncomputable section
open Complex Finset Matrix Function
namespace XXZ.Step61.Site.Fusion.Spin
open Bethe Step33 Step37 Step60.Fusion Zhou

variable {n : ℕ} {η u : ℂ} {θ : FcSite n}

theorem both_value (η u : ℂ) (θ : FcSite n) (k : ℕ) :
    both η u θ (order (2*n)) k = C η u θ k := by
  simp only [both,bulk,order,List.map_reverse,List.prod_reverse,List.map_ofFn,List.prod_ofFn,
    Function.comp_apply,id_eq,C,sitePower,diff_s,prod_mul_distrib]
  have h (i) : S η (u-θ i) k = sinh (shift η u k-θ i) := by
    unfold S shift
    congr 1
    ring
  have g (i) : S η (u+θ i) k = sinh (shift η u k+θ i) := by
    unfold S shift
    congr 1
    ring
  simp only [h,g]

theorem sector (M : ℕ) (η u : ℂ) (θ : FcSite n) :
    auxTrace M η u θ = sectorPart n (traceMap M η u θ (order (2*n))) := by
  ext s t
  change auxTrace M η u θ s t =
    traced M η u θ (order (2*n)) (basisAmplitude t) (sectorBits s)
  let F (k : ℕ) := rightD (cshift η u) M k *
    row M η u θ (order (2*n)) (slot k (basisAmplitude t)) k (sectorBits s)
  change auxTrace M η u θ s t = ∑ k ∈ range (M+1), F k
  rw [auxTrace,←Fin.sum_univ_eq_sum_range F]
  apply sum_congr rfl
  intro k _
  have he : middle M η u θ k t =
      rightD (cshift η u) M k • diagAux (leftD (cshift η u) M)
        (pass M η (fun i => u+θ i) (order (2*n)).reverse (slot k (basisAmplitude t))) := by
    funext l x
    simp only [middle,diagAux,show ket k.val t=slot k.val (basisAmplitude t) from rfl,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,pass_smul]
  rfl

theorem transfer (hs : sinh η ≠ 0) (hc : ∀ j, cshift η u j ≠ 0) (θ : FcSite n) (k : ℕ) :
    (cross (k+1) η u * sinh η ^ (2*(2*n))) •
        (auxTrace (k+1) η u θ * inhomogeneousSectorTransfer (2*n) n η θ (shift η u (k+1))) =
      higher (k+1) η u θ (order (2*n)) • auxTrace (k+2) η u θ +
      lower k η u θ (order (2*n)) • auxTrace k η u θ := by
  rw [sector,sector,sector,←sectorPart_rowTrace,
    sectorPart_mul _ _ _ (fun m w hw => fixed_trace _ _ _ _ w m hw)]
  ext s t
  have hh := (contract (k+1) hs u θ (order (2*n)) (basisAmplitude t) (sectorBits s)).symm.trans
    (split hc k θ (order (2*n)) (List.nodup_ofFn.mpr Function.injective_id) (basisAmplitude t)
      (sectorBits s))
  rw [show (order (2*n)).length = 2*n by simp [order]] at hh
  exact hh

end XXZ.Step61.Site.Fusion.Spin
end

/-! Zhou, Appendix B and Nepomechie (3.10) in the ordered-site
normalization of step65_station §1.1. The recurrences are proved
on the sampling circle; no analytic continuation of a quotient
through a zero of its denominator is used. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step61.Site.Fusion.Zhou
open Bethe Step33 Step37 Step37.FcWronskian

variable {n : ℕ} {η u : ℂ} {θ : FcSite n}

theorem common_step (η u : ℂ) (θ : FcSite n) (k : ℕ) :
    common η u θ (k+1) = common η u θ k * (boundary η u k * K η u k * C η u θ k) :=
  prod_range_succ _ _

def rescale (η u : ℂ) (M : ℕ) := Z η u M * K η u M / Spin.cross M η u

namespace Regular
variable (h : Regular η u θ)
include h

theorem row_form (k : ℕ) :
    boundary η u k =
      b η u (k+1) * b η u (2*k) / (b η u k * b η u (2*k+1)) * Z η u k :=
  (div_eq_iff (h.Z_ne k)).mp (h.row_ratio k)

theorem main_factor (M : ℕ) :
    rescale η u M * common η u θ M * (Spin.cross M η u * sinh η ^ (2*(2*n))) =
      Z η u M * (common η u θ M * g n η u M) := by
  rw [rescale,g,Spin.cross]
  field_simp [h.b_ne]

theorem upper_factor (M : ℕ) :
    rescale η u M * common η u θ M * Spin.higher M η u θ (order (2*n)) =
      common η u θ (M+1) := by
  rw [rescale,Spin.cross,Spin.higher,Spin.both_value,common_step,h.row_form]
  field_simp [h.b_ne]

theorem lower_factor (k : ℕ) :
    rescale η u (k+1) * common η u θ (k+1) * Spin.lower k η u θ (order (2*n)) =
      Z η u (k+1) * (quantum η u θ k / zeta η u (2*k+1) * Z η u k * common η u θ k) := by
  rw [rescale,Spin.cross,Spin.lower,Spin.both_value,common_step,h.row_form,
    quantum,zeta,K,K,show 2*(k+1)+1=2*k+3 by omega,show 2*(k+2)=2*k+4 by omega]
  field_simp [h.b_ne,h.c_ne]

theorem recurrence_at (k : ℕ) :
    raw η u θ (k+2) = Z η u (k+1) •
      (raw η u θ (k+1) * (g n η u (k+1) •
         inhomogeneousSectorTransfer (2*n) n η θ (shift η u (k+1))) -
        (quantum η u θ k / zeta η u (2*k+1) * Z η u k) • raw η u θ k) := by
  have he := congrArg (fun A : FcMat n => (rescale η u (k+1) * common η u θ (k+1)) • A)
    (Spin.transfer h.nonzero h.c_ne θ k)
  simp only [smul_add,smul_smul,h.main_factor,h.upper_factor,h.lower_factor] at he
  simp only [raw,smul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [mul_comm (g n η u (k+1)) (common η u θ (k+1))]
  exact eq_sub_of_add_eq he.symm

end Regular

theorem recurrence (hi : η.re = 0) (hs : sinh η ≠ 0) (hθ : ∀ i, ‖θ i‖ ≤ 1/8) :
    Recurrence η θ := fun u hu k => (show Regular η u θ from ⟨hi,hs,hu,hθ⟩).recurrence_at k

end XXZ.Step61.Site.Fusion.Zhou
end

noncomputable section
open Complex
namespace XXZ.Step61.Site.Fusion
open Step33 Step37 Step37.FcWronskian

variable {n : ℕ} {η : ℂ} {θ : FcSite n} {δ : ℝ} {P : Formula n}

theorem hierarchy (hi : η.re = 0) (hs : sinh η ≠ 0) (hθ : ∀ i, ‖θ i‖ ≤ 1/8) :
    Hierarchy η θ := (Zhou.recurrence hi hs hθ).hierarchy hi hs hθ

theorem ordered_bound (hP : UnscaledRead P) (hη : Eligible P η θ)
    (hi : η.re = 0) (hd : 0 < δ) (hl : δ ≤ 1)
    (hp : ∀ j : ℕ, 1 ≤ j → j ≤ n → δ ≤ ‖sinh (j*η)‖)
    (hθ : ∀ i, ‖θ i‖ ≤ 1/8) (j : Index n) (s t : Word n) :
    ‖recovered P (η,θ) j s t‖ ≤ Real.exp (200*n)/δ := by
  have hn : 0 < n := by rcases j with j|j <;> exact Nat.zero_lt_of_lt j.isLt
  exact coefficient_bound hn hP hη hi hd hl hp hθ (hierarchy hi hη.1 hθ) j s t

end XXZ.Step61.Site.Fusion
end

