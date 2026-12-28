import XXZ.PhaseFourDetRatIFT

/-! Step 60 isotropic §3. Two normalized rational solutions with
the same first input coincide. For two lifts it suffices to compare
Q(e z) / e^m at the limit. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Step65.Det.Isotropic.Rational
open Step61.Auxiliary Step61.Chart Step37.FcWronskian
variable {n m l : ℕ}

def sqNat (k : ℕ) := (k:ℂ)^2

theorem sqNat_inj : Function.Injective sqNat := by
  intro i j hij
  have he : i^2 = j^2 := by unfold sqNat at hij;exact_mod_cast hij
  nlinarith

theorem period (P Q : ℂ[X]) (hq : Q ≠ 0)
    (h : ∀ k, P.eval (sqNat (k+1))*Q.eval (sqNat k) =
      P.eval (sqNat k)*Q.eval (sqNat (k+1))) :
    ∃ a, P = C a * Q := by
  have hf := (finite_setOfPred_isRoot hq).preimage sqNat_inj.injOn
  obtain ⟨N,hN⟩ := hf.bddAbove
  have hn (k : ℕ) (hk : N < k) : Q.eval (sqNat k) ≠ 0 :=
    fun e => hk.not_ge (hN e)
  let a := P.eval (sqNat (N+1)) / Q.eval (sqNat (N+1))
  have he (j : ℕ) : P.eval (sqNat (N+1+j)) = a * Q.eval (sqNat (N+1+j)) := by
    induction j with
    | zero => simp [a,hn (N+1) (by omega)]
    | succ j ih =>
      apply mul_right_cancel₀ (hn (N+1+j) (by omega))
      rw [show N+1+j.succ = N+1+j+1 by omega,h,ih]
      ring
  refine ⟨a,eq_of_infinite_eval_eq _ _ ?_⟩
  apply (Set.infinite_range_of_injective
    (show Function.Injective (fun j : ℕ => sqNat (N+1+j)) from
      fun i j e => Nat.add_left_cancel (sqNat_inj e))).mono
  rintro _ ⟨j,rfl⟩
  simp [he]

theorem first_coeff_top (x : Point n m) : (first x).coeff m = 1 := by
  simp [first_coeff,Step61.Auxiliary.P]

theorem first_ne_zero (x : Point n m) : first x ≠ 0 := by
  intro h
  simpa [h] using first_coeff_top x

theorem first_unique (x y : Point n m) (hs : scalar x = scalar y)
    (he : full 0 K x = full 0 K y) (hf : first x = first y) : x = y := by
  let L := second (diag K) x
  let R := second (diag K) y
  have hh (k : ℕ) :
      (L-R).eval (sqNat (k+1))*(first y).eval (sqNat k) =
        (L-R).eval (sqNat k)*(first y).eval (sqNat (k+1)) := by
    let u := (k:ℂ)+1/2
    have hu : u ≠ 0 := by
      have h1 : (2*k+1:ℂ) ≠ 0 := by exact_mod_cast (by omega : 2*k+1 ≠ 0)
      intro h0
      apply h1
      unfold u at h0
      linear_combination 2*h0
    have hsum : s.eval (u^2) = sqNat (k+1)+sqNat k := by simp [u,s,sqNat];ring
    have hmul : t.eval (u^2) = sqNat (k+1)*sqNat k := by simp [u,t,sqNat];ring
    have e := full_eval hsum hmul x
    rw [he,hf,full_eval hsum hmul y] at e
    have h' := mul_left_cancel₀ (pow_ne_zero 2 hu) e
    rw [eval_sub,eval_sub]
    unfold L R
    linear_combination -h'
  obtain ⟨a,ha⟩ := period (L-R) _ (first_ne_zero y) hh
  have hL : L.coeff m = 0 := by simp [L,second_coeff,Step61.Auxiliary.S]
  have hR : R.coeff m = 0 := by simp [R,second_coeff,Step61.Auxiliary.S]
  have hz := congrArg (fun p : ℂ[X] => p.coeff m) ha
  simp only [coeff_sub,hL,hR,sub_self,coeff_C_mul,first_coeff_top,mul_one] at hz
  rw [←hz,map_zero,zero_mul] at ha
  have hw : second (diag K) x = second (diag K) y := sub_eq_zero.mp ha
  funext i
  cases i with
  | inl i =>
    have h := congrArg (fun p : ℂ[X] => p.coeff i.val) hf
    simpa [first_coeff,Step61.Auxiliary.P,i.isLt] using h
  | inr i =>
    by_cases h : i.val = m
    · have hm : m < 2*n-m+1 := by have := i.isLt;omega
      have e : i = ⟨m,hm⟩ := Fin.ext h
      rw [e]
      simpa [Step61.Auxiliary.scalar,Step61.Auxiliary.A,hm] using hs
    have e := congrArg (fun p : ℂ[X] => p.coeff i.val) hw
    simpa [second_coeff,Step61.Auxiliary.S,i.isLt,h] using e

def Factor (x : Point n m) (w : ℂ → Index n → ℂ) : Prop :=
  ∃ u V : ℂ → ℂ[X], Family u 0 ∧ Family V 0 ∧ u 0 = first x ∧ (V 0).eval 0 ≠ 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ), (u z).IsMonicOfDegree m ∧ Q n (w z) = small u z * V z

variable {x : Point n m} {y : Point n l} {w v : ℂ → Index n → ℂ}

theorem Factor.limit (h : Factor x w) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ k, k ≤ m → ∀ u : ℂ,
      Tendsto (fun z => (Q n (w z)).eval (z^2*u)/(z^2)^k) (𝓝[≠] (0:ℂ))
        (𝓝 ((0:ℂ)^(m-k)*(first x).eval u*a)) := by
  obtain ⟨U,V,hU,hV,hu,hv,he⟩ := h
  refine ⟨_,hv,?_⟩
  intro k hk u
  have ht : ContinuousAt (fun z => (z^2)^(m-k)*(U z).eval u*(V z).eval (z^2*u)) 0 :=
    ((show AnalyticAt ℂ (fun z : ℂ => (z^2)^(m-k)) 0 by fun_prop).mul
      (hU.value analyticAt_const) |>.mul
      (hV.value (show AnalyticAt ℂ (fun z : ℂ => z^2*u) 0 by fun_prop))).continuousAt
  have hh := ht.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
  simp only [hu,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at hh
  apply hh.congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hz'
  have hn : z ≠ 0 := hz'
  rw [hz.2,small,eval_mul,scaleRoots_eval_mul,hz.1.1]
  apply (eq_div_iff (pow_ne_zero _ (pow_ne_zero 2 hn))).mpr
  conv_rhs => rw [←Nat.sub_add_cancel hk,pow_add]
  ring

theorem Factor.compare (h : Factor x w) (g : Factor y v)
    (hle : m ≤ l) (he : ∃ᶠ z in 𝓝[≠] (0:ℂ), w z = v z) :
    m = l ∧ first x = first y := by
  obtain ⟨a,ha,ht⟩ := h.limit
  obtain ⟨b,hb,hu⟩ := g.limit
  have hh : C a * first x = C ((0:ℂ)^(l-m)*b) * first y := by
    apply Polynomial.funext
    intro u
    have eq := tendsto_nhds_unique_of_frequently_eq (ht m le_rfl u) (hu m hle u)
      (he.mono fun z hz => by rw [hz])
    rw [Nat.sub_self,pow_zero,one_mul] at eq
    rw [eval_mul,eval_C,eval_mul,eval_C]
    linear_combination eq
  have heq : m = l := by
    by_contra hn
    rw [zero_pow (show l-m ≠ 0 by omega),zero_mul,map_zero,zero_mul] at hh
    exact mul_ne_zero (C_ne_zero.mpr ha) (first_ne_zero x) hh
  subst l
  rw [Nat.sub_self,pow_zero,one_mul] at hh
  have hab := congrArg (fun p : ℂ[X] => p.coeff m) hh
  simp only [coeff_C_mul,first_coeff_top,mul_one] at hab
  rw [←hab] at hh
  exact ⟨rfl,mul_left_cancel₀ (C_ne_zero.mpr ha) hh⟩

theorem Factor.separate (h : Factor x w) (g : Factor y v)
    (hne : m ≠ l ∨ first x ≠ first y) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), w z ≠ v z := by
  by_contra hn
  have he : ∃ᶠ z in 𝓝[≠] (0:ℂ), w z = v z := hn
  rcases le_total m l with hl|hl
  · obtain ⟨h1,h2⟩ := h.compare g hl he
    exact hne.elim (· h1) (· h2)
  obtain ⟨h1,h2⟩ := g.compare h hl (he.mono fun _ e => e.symm)
  exact hne.elim (· h1.symm) (· h2.symm)

end XXZ.Step65.Det.Isotropic.Rational
