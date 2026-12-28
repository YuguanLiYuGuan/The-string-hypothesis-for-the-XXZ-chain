import XXZ.PhaseFourSiteFusionReadout

/-! Step60_literature (4) at auxiliary spin 1/2 and step65_station
§1.1. Check both site shifts against the actual physical transfer
matrix, including the missing powers of sinh η. -/
noncomputable section
open Complex Finset Function
namespace XXZ.Step61.Site.Fusion
open Bethe Step33 Step37

variable {I : Type} [DecidableEq I] {n : ℕ} {η u : ℂ} {θ : FcSite n}

theorem pass_append (M : ℕ) (η : ℂ) (v : I → ℂ) (a b : List I) (f : Aux I) :
    pass M η v (a ++ b) f = pass M η v a (pass M η v b f) := by
  induction a with
  | nil => rfl
  | cons i a ih => rw [List.cons_append,pass,pass,ih]

theorem pass_congr (M : ℕ) (η : ℂ) (v : I → ℂ) (a : List I) (f g : Aux I)
    (he : ∀ k ≤ M, ∀ x, f k x = g k x) :
    ∀ k ≤ M, ∀ x, pass M η v a f k x = pass M η v a g k x := by
  induction a with
  | nil => exact he
  | cons i a ih =>
    intro k hk x
    rw [pass,pass,gate,gate,ih k hk x]
    split_ifs
    · rw [ih _ (by omega)]
    · rfl
    · rw [ih _ (by omega)]
    · rfl

private theorem swap_aux (j : I) (s : Bool) (x : I → Bool) :
    addAux s x ∘ Equiv.swap none (some j) = addAux (x j) (update x j s) := by
  funext k
  cases k with
  | none => simp [addAux]
  | some k =>
    by_cases h : k=j
    · subst k;simp [addAux]
    simp [addAux,Equiv.swap_apply_of_ne_of_ne,h]

def Pair (c : ℂ) (f : Aux I) (g : SpinAmplitudes (Option I)) :=
  ∀ b : Bool, ∀ x, f b.toNat x = c*g (addAux b x)

theorem Pair.step {c : ℂ} {f : Aux I} {g : SpinAmplitudes (Option I)} (h : Pair c f g)
    (hs : sinh η ≠ 0) (v : ℂ) (j : I) :
    Pair (sinh η*c) (gate 1 η v j f) (localR none (some j) η v g) := by
  have h₀ : ∀ x, f 0 x = c * g (addAux false x) := h false
  have h₁ : ∀ x, f 1 x = c * g (addAux true x) := h true
  intro b x
  cases b <;> cases e : x j <;>
    simp [gate,localR,swapSpin,swap_aux,show addAux false x none=false from rfl,
      show addAux true x none=true from rfl,show addAux true x (some j)=x j from rfl,
      show addAux false x (some j)=x j from rfl,e,h₀,h₁] <;> field_simp

theorem Pair.both {c : ℂ} {f : Aux I} {g : SpinAmplitudes (Option I)} (h : Pair c f g)
    (hs : sinh η ≠ 0) (u : ℂ) (δ : I → ℂ) (a : List I) :
    Pair (sinh η^(2*a.length)*c)
      (pass 1 η (fun i => u-δ i) a (pass 1 η (fun i => u+δ i) a.reverse f))
      (inhomogeneousSpinRow none η (Option.elim' 0 δ) (a.map some) u g) := by
  induction a generalizing c f g with
  | nil => simpa [pass,inhomogeneousSpinRow] using h
  | cons i a ih =>
    rw [List.reverse_cons,pass_append,pass,pass,pass,List.map_cons,
      inhomogeneousSpinRow,List.length_cons]
    have ht := (ih (h.step hs (u+δ i) i)).step hs (u-δ i) i
    rw [show sinh η^(2*(a.length+1))*c =
      sinh η*(sinh η^(2*a.length)*(sinh η*c)) by rw [mul_add,pow_add];ring]
    exact ht

theorem pair_ket (b : Bool) (t : Word n) :
    Pair 1 (ket b.toNat t) (auxKet b (basisAmplitude t)) := by
  intro a x
  cases b <;> cases a <;> simp [ket,auxKet,addAux,comp_def]

theorem aux_one (hs : sinh η ≠ 0) (hc : ∀ i ≤ 1, cshift η u i ≠ 0) (θ : FcSite n) :
    auxTrace 1 η u θ =
      (sinh η)^(2*(2*n)) • inhomogeneousSectorTransfer (2*n) n η θ u := by
  have hD (k : ℕ) (hk : k ≤ 1) (l : ℕ) (hl : l ≤ 1) :
      leftD (cshift η u) 1 l * rightD (cshift η u) 1 k = 1 := by
    interval_cases k <;> interval_cases l <;>
      simp [leftD,rightD,hc 0 (by omega),hc 1 le_rfl]
  ext s t
  have h (b : Bool) :
      pass 1 η (fun i => u-θ i) (order (2*n)) (middle 1 η u θ b.toNat t) b.toNat (sectorBits s) =
      sinh η^(2*(2*n)) * inhomogeneousSpinRow none η (Option.elim' 0 θ)
        ((order (2*n)).map some) u (auxKet b (basisAmplitude t)) (addAux b (sectorBits s)) := by
    have hb : b.toNat ≤ 1 := by cases b <;> simp
    have ht := (pair_ket b t).both hs u θ (order (2*n)) b (sectorBits s)
    rw [show (order (2*n)).length = 2*n by simp [order],mul_one] at ht
    rw [←ht]
    apply pass_congr _ _ _ _ _ _ _ _ hb
    intro l hl x
    rw [middle,hD _ hb _ hl,one_mul]
  rw [auxTrace,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,inhomogeneousSectorTransfer,
    partialTrace,mul_add]
  exact congrArg₂ (·+·) (h false) (h true)

end XXZ.Step61.Site.Fusion

end

/-! Initial conditions for the finite hierarchy. For M=0 the
single term in the trace gives precisely the site polynomial. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Fusion
open Bethe Step33 Step37 Step60.Fusion

variable {I : Type} [DecidableEq I] {n : ℕ} {η u : ℂ} {θ : FcSite n}

theorem pass_zero (η : ℂ) (v : I → ℂ) (a : List I) (f : Aux I) (x : I → Bool) :
    pass 0 η v a f 0 x = (a.map (sinh ∘ v)).prod * f 0 x := by
  induction a with
  | nil => simp [pass]
  | cons i a ih =>
    rw [pass,gate]
    cases x i <;> simp [ih,mul_assoc]

theorem aux_zero (η u : ℂ) (θ : FcSite n) : auxTrace 0 η u θ = sitePower θ u • 1 := by
  ext s t
  have he : sitePower θ u = (∏ i, sinh (u-θ i)) * ∏ i, sinh (u+θ i) := by
    simp only [sitePower,diff_s,prod_mul_distrib]
  rw [auxTrace,Fin.sum_univ_succ]
  simp [pass_zero,middle,
    leftD,rightD,ket,sectorBasis_entry,he,order,List.prod_ofFn,mul_assoc]

theorem amplitude_zero (η : ℂ) (hu : ‖exp u‖ = 4) (θ : FcSite n) :
    amplitude 0 η u θ = (weight η u * sitePower θ u) • 1 := by
  have h : 0 < u.re := by linarith [(center_bounds hu).1]
  have hs : sinh (2*u) ≠ 0 := sinh_right (by rw [two_mul,add_re];linarith)
  have hc := cosh_right h
  have hd := mul_ne_zero hs hc
  rw [amplitude,aux_zero,smul_smul,cshift,shift_zero,Nat.cast_zero,zero_mul,add_zero,
    div_self hd,mul_one]

set_option maxHeartbeats 600000 in
theorem amplitude_one (hi : η.re = 0) (hs : sinh η ≠ 0) (hu : ‖exp u‖ = 4)
    (θ : FcSite n) :
    denominators η u θ 1 • amplitude 1 η u θ =
      (weight η u * sitePower θ u) • fused u 1 η θ := by
  have h : 0 < u.re := by linarith [(center_bounds hu).1]
  have hc (j : ℕ) : cshift η u j ≠ 0 := cosh_right (shift_pos hi.ge h j)
  have hu₁ : sinh u ≠ 0 := sinh_right h
  have hu₂ : cosh u ≠ 0 := cosh_right h
  have hv : sinh (2*u+η) ≠ 0 := sinh_right (by rw [two_mul,add_re,add_re,hi];linarith)
  have hw : cosh (u+η) ≠ 0 := cosh_right (by rw [add_re,hi];linarith)
  have he : fused u 1 η θ = inhomogeneousSectorTransfer (2*n) n η θ u := by
    simp only [fused,Step60.Cycle.F,shift_zero]
  rw [amplitude,aux_one hs (fun i _ => hc i),he,smul_smul,smul_smul]
  apply congrArg (fun c : ℂ => c • inhomogeneousSectorTransfer (2*n) n η θ u)
  rw [denominators,prod_range_one,d,shift_zero,cshift,shift_succ,shift_zero,
    numeratorD,normDen,Nat.cast_one,one_mul,sinh_two_mul]
  field_simp

theorem d_regular (hi : η.re = 0) (hs : sinh η ≠ 0) (hu : ‖exp u‖ = 4)
    (hθ : ∀ i, ‖θ i‖ ≤ 1/8) (j : ℕ) : d η u θ j ≠ 0 := by
  have h : 0 < u.re := by linarith [(center_bounds hu).1]
  have hp := (center_bounds (pure_center hi hu j)).1
  have hv : sinh (shift η u j) ≠ 0 := sinh_right (by linarith)
  have hw : cosh (shift η u j + η) ≠ 0 := cosh_right (by rw [add_re,hi];linarith)
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hv) hw)
    (prod_ne_zero_iff.mpr ?_)) (den n hi.ge hs h j)
  intro i _
  have hi' := abs_le.mp ((abs_re_le_norm (θ i)).trans (hθ i))
  rw [diff_s]
  exact mul_ne_zero (sinh_right (by rw [sub_re];linarith)) (sinh_right (by rw [add_re];linarith))

end XXZ.Step61.Site.Fusion

end

/-! Step65_station §1.1. This module reduces (5) to the general
fusion recurrence with the scalar factors cancelled. It also gives
the resulting coefficient bound on the original ordered sites.
No truncation at a root of unity is assumed. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Fusion
open Bethe Step33 Step37 Step37.FcWronskian Step60.Fusion

variable {n : ℕ} {P : Formula n} {η u : ℂ} {θ : FcSite n} {δ : ℝ}

/-- The general finite fusion recurrence after the scalar cancellation
in step65_station §1.1, restricted to the contour used for interpolation. -/
def Hierarchy (η : ℂ) (θ : FcSite n) :=
  ∀ u : ℂ, ‖exp u‖ = 4 → ∀ k : ℕ,
    d η u θ (k+1) • amplitude (k+2) η u θ =
      amplitude (k+1) η u θ *
        inhomogeneousSectorTransfer (2*n) n η θ (shift η u (k+1)) -
      a η u θ (k+1) • amplitude k η u θ

theorem Hierarchy.identify (hh : Hierarchy η θ) (hi : η.re = 0) (hs : sinh η ≠ 0)
    (hu : ‖exp u‖ = 4) (k : ℕ) :
    denominators η u θ k • amplitude k η u θ =
      (weight η u * sitePower θ u) • fused u k η θ := by
  induction k using Nat.twoStepInduction with
  | zero => simp [denominators,amplitude_zero η hu,fused,Step60.Cycle.F]
  | one => exact amplitude_one hi hs hu θ
  | more k hk hl =>
    have he : fused u (k+2) η θ =
        fused u (k+1) η θ * inhomogeneousSectorTransfer (2*n) n η θ (shift η u (k+1)) -
          (d η u θ k * a η u θ (k+1)) • fused u k η θ := by
      rw [fused,Step60.Cycle.F_step,Nat.zero_add]
      rfl
    have hp (j) : denominators η u θ (j+1) = denominators η u θ j * d η u θ j :=
      prod_range_succ _ _
    rw [hp,mul_smul,hh u hu k,smul_sub,←Matrix.smul_mul,hl,he,smul_sub,←Matrix.smul_mul,
      hp k,mul_smul (denominators _ _ _ _) (d _ _ _ _),smul_comm (denominators _ _ _ _) (d _ _ _ _),
      smul_comm (denominators _ _ _ _) (a _ _ _ _),hk,
      smul_comm (weight _ _ * sitePower _ _) (d _ _ _ _ * a _ _ _ _),mul_smul (d _ _ _ _) (a _ _ _ _)]

theorem Hierarchy.products (hh : Hierarchy η θ) (hP : UnscaledRead P) (hη : Eligible P η θ)
    (hi : η.re = 0) (hθ : ∀ i, ‖θ i‖ ≤ 1/8) (hu : ‖exp u‖ = 4) (k : ℕ) :
    Fusion.products P u (k+1) η θ = amplitude k η u θ := by
  have hp : 0 < u.re := by linarith [(center_bounds hu).1]
  have hd : denominators η u θ k ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => d_regular hi hη.1 hu hθ j
  apply smul_right_injective _ hd
  exact (matrix_identity hP hη hp (fun j _ => den n hi.ge hη.1 hp j)
    (fun j _ => cosh_right (shift_pos hi.ge hp j))).trans (hh.identify hi hη.1 hu k).symm

theorem Hierarchy.measured (hh : Hierarchy η θ) (hn : 0 < n)
    (hP : UnscaledRead P) (hη : Eligible P η θ)
    (hi : η.re = 0) (hθ : ∀ i, ‖θ i‖ ≤ 1/8) : Measured P η θ := by
  intro u hu j hj s t
  cases j with
  | zero => omega
  | succ j =>
    have h : Strip j η u := ⟨(center_bounds hu).1,(center_bounds hu).2,by simp [hi]⟩
    rw [hh.products hP hη hi hθ hu j,Nat.cast_succ]
    exact amplitude_bound hn h hθ s t

theorem coefficient_bound (hn : 0 < n) (hP : UnscaledRead P) (hη : Eligible P η θ)
    (hi : η.re = 0) (hd : 0 < δ) (hl : δ ≤ 1)
    (hp : ∀ j : ℕ, 1 ≤ j → j ≤ n → δ ≤ ‖sinh (j*η)‖)
    (hθ : ∀ i, ‖θ i‖ ≤ 1/8) (hh : Hierarchy η θ)
    (j : Index n) (s t : Word n) :
    ‖recovered P (η,θ) j s t‖ ≤ Real.exp (200*n)/δ :=
  (hh.measured hn hP hη hi hθ).coefficients hn hi hη.1 hd hl hp j s t

end XXZ.Step61.Site.Fusion

end

