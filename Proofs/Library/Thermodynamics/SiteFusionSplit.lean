import XXZ.PhaseFourSiteFusionPass

/-! Both summands of the auxiliary trace, before taking that trace. -/
noncomputable section
open Complex Function
namespace XXZ.Step61.Site.Fusion.Spin
open Zhou

variable {I : Type} [DecidableEq I] {M : ℕ} {η u : ℂ} {f g z : Aux I}

def Agree (M : ℕ) (f g : Aux I) := ∀ l ≤ M, ∀ x, f l x = g l x

omit [DecidableEq I] in
theorem Agree.refl (M : ℕ) (f : Aux I) : Agree M f f := fun _ _ _ => rfl

omit [DecidableEq I] in
theorem Agree.trans (h : Agree M f g) (h' : Agree M g z) : Agree M f z :=
  fun l hl x => (h l hl x).trans (h' l hl x)

theorem Agree.gate (h : Agree M f g) (η v : ℂ) (i : I) :
    Agree M (gate M η v i f) (gate M η v i g) :=
  pass_congr M η (fun _ => v) [i] f g h

theorem Agree.pass (h : Agree M f g) (η : ℂ) (v : I → ℂ) (a : List I) :
    Agree M (pass M η v a f) (pass M η v a g) := pass_congr M η v a f g h

omit [DecidableEq I] in
theorem Agree.smul (h : Agree M f g) (c : ℂ) : Agree M (c • f) (c • g) :=
  fun l hl x => congrArg (c * ·) (h l hl x)

omit [DecidableEq I] in
theorem Agree.diag (h : Agree M f g) (d : ℕ → ℂ) : Agree M (diagAux d f) (diagAux d g) :=
  fun l hl x => congrArg (d l * ·) (h l hl x)

omit [DecidableEq I] in
theorem Eqv.left {f g : Space I} (h : Eqv M f g) (η u : ℂ) :
    Eqv M (atLeft M η u f) (atLeft M η u g) :=
  (h.bridge _ _).diag _

theorem Eqv.jointPass {f g : Space I} (h : Eqv M f g) (η : ℂ) (v : I → ℂ) (a : List I) :
    Eqv M (jointPass M η v a f) (jointPass M η v a g) := by
  induction a with
  | nil => exact h
  | cons i a ih => exact (ih.fresh η (v i+M*η) i).old η (v i) i

def bulk (η : ℂ) (v : I → ℂ) (a : List I) (k : ℕ) := (a.map (fun i => S η (v i) k)).prod

def both (η u : ℂ) (θ : I → ℂ) (a : List I) (k : ℕ) :=
  bulk η (fun i => u-θ i) a k * bulk η (fun i => u+θ i) a.reverse k

def higher (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I) :=
  b η u (2*M) * b η u (M+1) * both η u θ a M

def lower (k : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I) :=
  (b η u k * cshift η u (k+1) / cshift η u k) *
    (b η u (2*(k+2)) * cshift η u (k+1) / cshift η u (k+2)) * both η u θ a (k+2)

theorem joint_sym (M : ℕ) (η : ℂ) (v : I → ℂ) (a : List I) (f : Aux I) :
    Eqv M (jointPass M η v a (inc f)) (inc (bulk η v a M • pass (M+1) η v a f)) := by
  induction a with
  | nil => simp [jointPass,bulk,pass,Eqv.refl]
  | cons i a ih =>
    rw [jointPass,pass,show bulk η v (i::a) M = S η (v i) M * bulk η v a M from rfl]
    apply ((ih.fresh η (v i+M*η) i).old η (v i) i).trans
    intro b l hl x
    rw [←show joint M η (v i) i (inc (bulk η v a M • pass (M+1) η v a f)) =
      old M η (v i) i (fresh η (v i+M*η) i (inc (bulk η v a M • pass (M+1) η v a f))) from rfl,
      symmetric _ _ _ _ _ hl,gate_smul]
    simp only [inc,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem joint_quot (M : ℕ) (η : ℂ) (v : I → ℂ) (a : List I) (f : Space I) :
    Agree M (quot (jointPass (M+1) η v a f))
      (bulk η v a (M+2) • pass M η v a (quot f)) := by
  induction a with
  | nil => simp [jointPass,bulk,pass,Agree.refl]
  | cons i a ih =>
    rw [jointPass,pass,
      show bulk η v (i::a) (M+2) = S η (v i) (M+2) * bulk η v a (M+2) from rfl,
      mul_smul,←gate_smul]
    refine Agree.trans ?_ ((ih.gate η (v i) i).smul (S η (v i) (M+2)))
    intro l hl x
    exact quotient _ _ _ _ (show l < M+1 by omega) _

theorem double_sym (hc : ∀ j, cshift η u j ≠ 0) (M : ℕ) (θ : I → ℂ) (a : List I) (f : Aux I) :
    Eqv M (double M η u θ a (inc f))
      (inc (higher M η u θ a • diagAux (rightD (cshift η u) (M+1))
        (row (M+1) η u θ a f))) := by
  let v := fun i => u-θ i
  let w := fun i => u+θ i
  let l := leftD (cshift η u) (M+1)
  let z := bulk η w a.reverse M • pass (M+1) η w a.reverse f
  let y := b η u (2*M) • diagAux l z
  have hL : Eqv M (atLeft M η u (inc z)) (inc y) := fun t _ hl x => left_sym hc hl z t x
  have hh := ((joint_sym M η w a.reverse f).left η u).trans hL
  have he := ((hh.jointPass η v a).trans (joint_sym M η v a y)).right η u
  apply he.trans
  intro t j hj x
  rw [right_sym hc hj]
  simp only [y,z,l,row,diag_smul,pass_smul,higher,both,inc,Pi.smul_apply,smul_eq_mul,v,w]
  ring

theorem double_quot (hc : ∀ j, cshift η u j ≠ 0) (M : ℕ) (θ : I → ℂ) (a : List I) (f : Space I) :
    Agree M (quot (double (M+1) η u θ a f))
      (lower M η u θ a • diagAux (rightD (cshift η u) M) (row M η u θ a (quot f))) := by
  let v := fun i => u-θ i
  let w := fun i => u+θ i
  let l := leftD (cshift η u) M
  let r := rightD (cshift η u) M
  let L := b η u M * cshift η u (M+1) / cshift η u M
  let R := b η u (2*(M+2)) * cshift η u (M+1) / cshift η u (M+2)
  let z := jointPass (M+1) η w a.reverse f
  let y := atLeft (M+1) η u z
  let t := jointPass (M+1) η v a y
  have h₁ : Agree M (quot y) (L • diagAux l (quot z)) :=
    fun _ hl x => left_quot hc hl z x
  have h₂ : Agree M (quot (double (M+1) η u θ a f)) (R • diagAux r (quot t)) :=
    fun _ hl x => right_quot hc hl t x
  have h₃ := h₁.trans (((joint_quot M η w a.reverse f).diag l).smul L)
  have h₄ := (joint_quot M η v a y).trans ((h₃.pass η v a).smul (bulk η v a (M+2)))
  apply (h₂.trans ((h₄.diag r).smul R)).trans
  intro j _ x
  simp only [row,diag_smul,pass_smul,lower,both,Pi.smul_apply,smul_eq_mul,v,w,l,r,L,R]
  ring

end XXZ.Step61.Site.Fusion.Spin
end

/-! Split the trace into its symmetric subspace and quotient.
No invariant complement is needed. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Fusion.Spin
open Bethe

variable {I : Type} [DecidableEq I] {M : ℕ} {η u : ℂ}

def value (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I) (w : SpinAmplitudes I)
    (x : I → Bool) (s : Bool) (k : ℕ) :=
  product M η u θ a (basis s k w) s k x

def total (M : ℕ) (η u : ℂ) (θ : I → ℂ) (a : List I) (w : SpinAmplitudes I)
    (x : I → Bool) :=
  (∑ k ∈ range (M+1), value M η u θ a w x false k) +
    ∑ k ∈ range (M+1), value M η u θ a w x true k

omit [DecidableEq I] in
theorem inc_zero (w : SpinAmplitudes I) : inc (slot 0 w) = basis false 0 w := by
  funext b l x
  cases b <;> simp [inc,slot,basis]

omit [DecidableEq I] in
theorem inc_succ (w : SpinAmplitudes I) (k : ℕ) :
    inc (slot (k+1) w) = basis false (k+1) w + basis true k w := by
  funext b l x
  cases b <;> simp [inc,slot,basis]

omit [DecidableEq I] in
theorem quot_true (w : SpinAmplitudes I) (k : ℕ) :
    quot (basis true k w) = slot k w := by
  funext l x
  simp [quot,basis]

omit [DecidableEq I] in
theorem Eqv.basis_top (M : ℕ) (w : SpinAmplitudes I) :
    Eqv M (basis true M w) (inc (slot (M+1) w)) := by
  intro b l hl x
  cases b <;> simp [inc,slot,basis,show l≠M+1 by omega]

theorem Eqv.double {f g : Space I} (h : Eqv M f g) (η u : ℂ) (θ : I → ℂ) (a : List I) :
    Eqv M (double M η u θ a f) (double M η u θ a g) :=
  ((((h.jointPass η _ a.reverse).left η u).jointPass η _ a).right η u)

theorem split (hc : ∀ j, cshift η u j ≠ 0) (M : ℕ) (θ : I → ℂ) (a : List I) (ha : a.Nodup)
    (w : SpinAmplitudes I) (x : I → Bool) :
    total (M+1) η u θ a w x =
      higher (M+1) η u θ a * traced (M+2) η u θ a w x +
      lower M η u θ a * traced M η u θ a w x := by
  let F := product (M+1) η u θ a
  let G := double (M+1) η u θ a
  let T (j k : ℕ) := rightD (cshift η u) j k * row j η u θ a (slot k w) k x
  let H k := higher (M+1) η u θ a * T (M+2) k
  let D k := lower M η u θ a * T M k
  let A := value (M+1) η u θ a w x false
  let B := value (M+1) η u θ a w x true
  have he (f : Space I) : Eqv (M+1) (F f) (G f) := (reorder _ _ _ _ _ ha f).symm
  have ht (b : Bool) (l : ℕ) (hl : l ≤ M+1) :
      G (inc (slot (l+b.toNat) w)) b l x = H (l+b.toNat) :=
    double_sym hc _ θ a _ b l hl x
  have h0 : A 0 = H 0 := by
    have e := ht false 0 (by omega)
    rw [Bool.toNat_false,Nat.add_zero,inc_zero] at e
    exact (he (basis false 0 w) false 0 (by omega) x).trans e
  have hM : B (M+1) = H (M+2) := by
    have h := (Eqv.basis_top (M+1) w).double η u θ a
    exact ((he (basis true (M+1) w)).trans h true _ le_rfl x).trans (ht true _ le_rfl)
  have hv (k : ℕ) (hk : k ≤ M) : A (k+1) + B k = H (k+1) + D k := by
    have hs := (he (inc (slot (k+1) w)) false (k+1) (by omega) x).trans
      (ht false (k+1) (by omega))
    unfold F at hs
    rw [inc_succ,product_add,Pi.add_apply,Pi.add_apply,Pi.add_apply] at hs
    have hu := double_quot hc M θ a (basis true k w) k hk x
    rw [quot_true] at hu
    change quot (G (basis true k w)) k x = D k at hu
    have hq : B k - F (basis true k w) false (k+1) x = D k := by
      rw [←hu,quot,←he _ true k (by omega),←he _ false (k+1) (by omega)]
      rfl
    change A (k+1) + F (basis true k w) false (k+1) x = H (k+1) at hs
    linear_combination hs + hq
  have hm := sum_congr (s₁:=range (M+1)) rfl (fun k hk => hv k (Nat.le_of_lt_succ (mem_range.mp hk)))
  simp only [sum_add_distrib] at hm
  unfold traced
  rw [mul_sum,mul_sum]
  change (∑ k ∈ range (M+2), A k) + ∑ k ∈ range (M+2), B k =
    (∑ k ∈ range (M+3), H k) + ∑ k ∈ range (M+1), D k
  rw [sum_range_succ' A,sum_range_succ B,sum_range_succ H,sum_range_succ' H,h0,hM]
  linear_combination hm

end XXZ.Step61.Site.Fusion.Spin
end
