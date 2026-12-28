import Bridge.Odd525
import Bridge.ColumnP
import StringsIX.HighestIXNoSource
import StringsIX.HighestIXReverseThermal

/-!
The scalar identities `Plane.Term.TermData` for the column of the finite chain with n temperature pairs and one extra site of
highest weight ε/2 (12_endpoints.tex:145-196), for the numerators `numT` of `Bridge.Odd525`.

| Field of `TermData` | Declaration | Used from StringsIX |
|---|---|---|
| `base` | `Bridge.fusionP` | the column of the pairs |
| `first` | `numT_one` | |
| `even`: at ε = 0 the 𝒯_D are the values of the column of the pairs | `numT_zero` | `Ends.raw_zero`, `Branch.agree` |
| `even`: z and -z give the same values | | `Highest.Reversal.even` |
| `three`: (3.24) | premise `Three` | |
| `last`: the relation for 𝒯_{s+1} | `numT_last` | `Ends.closure` |
| `period` | `numT_period` | |
| `degree` | `numT_degree` | `Ends.raw_diff` |

* `termData_of_three`: all fields, from (3.24) for the numerators.  `Bridge.TermActual` proves (3.24).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rows
open Plane Distinct.ColumnTrace
open XXZ.StringsIX.Highest (Branch Param Vec Space distinguished normPair)
open XXZ.StringsIX.Highest.Ends
open XXZ.StringsIX.Resonance.Opp.Absolute (atMid atMid_line)
open XXZ.StringsIX.QtmClose (weights shift_physical shift_nonzero shift_eta Angle pairs_length)
open XXZ.StringsIX.Terminal (orbit arg0)

section Sites
variable {n : ℕ} (c : XXZ.StringsIX.Resonance.Model)

/-- The arguments (ξ_i - y - mη)/2 of the temperature sites. -/
abbrev siteU (m : ℕ) (lam : Fin n → ℂ) (y : ℂ) : Sites n → ℂ :=
  shifted (weights c) (shift (weights c) (toBeta (weights c) lam)) m y

/-- qtm_D(λ; y) for the model c and the field z. -/
abbrev qtm (z : ℝ) (n : ℕ) : ℕ → (Fin n → ℂ) → ℂ → ℂ := colT (shift_physical c) (shift_nonzero c) z n

/-- The denominators of the two sides. -/
theorem exD_orbit (α x₀ : ℝ) (m : ℕ) (y : ℂ) : Term.exD α x₀ (m+1) y = orbit m (etaP α) (x₀ + π * Complex.I - y) := by
  unfold Term.exD orbit Raw.phiH
  rw [Nat.add_sub_cancel]
  refine Finset.prod_nbij' (fun j => j-1) (fun i => i+1) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj; omega
  · intro j hj; omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
    congr 1
    rw [Nat.add_sub_cancel]; push_cast; ring

/-! ### ε = 0 -/

/-- qtm_{m+1} as the component of the column of height m at the first word of the pairs. -/
theorem qtm_succ (ζ : ℝ) (m : ℕ) (lam : Fin n → ℂ) (y : ℂ) : qtm c ζ n (m+1) lam y =
    Distinct.ColumnTrace.column (weights c) ζ (shift (weights c) (toBeta (weights c) lam)) (pairs n) m y
      ((thermal (shift_physical c) (shift_nonzero c) ζ n).w (toBeta (weights c) lam)) (Singlet.canonical n) := by
  obtain ⟨hx, -, -⟩ := thermal_spec (shift_physical c) (shift_nonzero c) ζ n
  rw [← hx]
  exact Frame.succ _ _ _ _ _

/-- Field `even`, first half: at ε = 0 the numerator is the scalar of the extra site times the value of the column of the
pairs. -/
theorem numT_zero (T₁ : (Fin n → ℂ) → ℂ → ℂ) (B : ∀ ζ : ℝ, Branch c ζ n) (lam : Fin n → ℂ) (ζ : ℝ)
    (h : (B ζ).top (toBeta (weights c) lam) =
      (thermal (shift_physical c) (shift_nonzero c) ζ n).w (toBeta (weights c) lam)) {m : ℕ} (hm : 1 ≤ m) (y : ℂ) :
    numT c T₁ B (m+1) lam 0 ζ y = orbit m (c.eta 0) (c.w - y) * qtm c ζ n (m+1) lam y := by
  have e : (c.w - y - (((m+1:ℕ):ℂ)-2) * c.eta 0 - 0)/2 = (c.w - y - ((m:ℂ)-1) * c.eta 0)/2 := by push_cast; ring
  unfold numT
  rw [ite_eq_right (by omega), Nat.add_sub_cancel, e, qtm_succ, ← h]
  refine (raw_zero c _ _ _ (Singlet.canonical n) ζ m).trans ?_
  rw [product]
  unfold Distinct.ColumnTrace.column
  rw [shift_eta]
  rfl

/-! ### The period -/

/-- The weights of the extra site change by the sign of the diagonal when v is replaced by v - πi. -/
theorem step_flip (e v : ℂ) (x y : Bool) (i k : Fin c.s) :
    step c e (v - π * Complex.I) x y i k = (if x = y then -1 else 1) * step c e v x y i k := by
  by_cases h : x = y
  · subst h
    rw [same, same, ite_eq_left rfl]
    split_ifs
    · rw [show v - π * Complex.I + e/2 - position c e x i = v + e/2 - position c e x i - π * Complex.I by ring, sinh_flip]; ring
    · ring
  · obtain rfl : y = !x := by cases x <;> cases y <;> simp_all
    rw [XXZ.StringsIX.Highest.Ends.flip, XXZ.StringsIX.Highest.Ends.flip, ite_eq_right h, one_mul]

/-- The column of height one changes sign when all arguments are shifted by -πi. -/
theorem raw_flip (e v : ℂ) (u : Sites n → ℂ) (w : Vec c n) (i : Space c n) (ζ : ℝ) :
    raw c e (v - π * Complex.I) (fun l => u l - π * Complex.I) w i ζ 1 = - raw c e v u w i ζ 1 := by
  obtain ⟨e1, e2, e3, e4⟩ := entry_one c e v
  obtain ⟨f1, f2, f3, f4⟩ := entry_one c e (v - π * Complex.I)
  have t (k j : ℕ) (l : Fin c.s) : thermalStep c 1 k (fun l => u l - π * Complex.I) w l j i.2 =
      (-1)^(j+k) * thermalStep c 1 k u w l j i.2 := by
    refine (ordered_flip (f := Complex.sinh) sinh_flip 1 (c.eta 0) u _ k (pairs n) j i.2).trans ?_
    rw [pairs_length, add_assoc, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rfl
  unfold raw close
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, e1, e2, e3, e4, f1, f2, f3, f4,
    t, step_flip, pow_zero, pow_one, ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Field `period`: N_2(y + 2πi) = -N_2(y). -/
theorem numT_period (T₁ : (Fin n → ℂ) → ℂ → ℂ) (B : ∀ ζ : ℝ, Branch c ζ n) (lam : Fin n → ℂ) (ε : ℂ) (ζ : ℝ) (y : ℂ) :
    numT c T₁ B 2 lam ε ζ (y + 2 * π * Complex.I) = - numT c T₁ B 2 lam ε ζ y := by
  unfold numT
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ← raw_flip]
  congr 1
  · ring
  · funext l; unfold shifted; ring

/-! ### The relation for 𝒯_{s+1} -/

/-- qtm_1 as the product over the temperature sites. -/
abbrev vacT (lam : Fin n → ℂ) (y : ℂ) : ℂ :=
  Distinct.ColumnTrace.vacuum (weights c) (shift (weights c) (toBeta (weights c) lam)) (pairs n) y

/-- The column of height zero is a scalar. -/
theorem raw_none (e v : ℂ) (lam : Fin n → ℂ) (y : ℂ) (w : Vec c n) (i : Space c n) (ζ : ℝ) :
    raw c e v (siteU c 0 lam y) w i ζ 0 = vacT c lam y * w i := by
  refine Eq.trans ?_ (column_zero ζ (shift (weights c) (toBeta (weights c) lam)) (pairs n) y (fun x => w (i.1,x)) i.2)
  unfold raw close Distinct.ColumnTrace.column action
  congr 1
  rw [Finset.sum_range_one, Finset.sum_range_one, Finset.sum_range_one]
  congr 1
  have h (l : Fin c.s) : entry c e v (0-0) 0 0 i.1 l = if i.1 = l then 1 else 0 := by
    change (if (0:ℕ) = 0 then (1 : XXZ.StringsIX.Highest.Ends.Mat c.s) else 0) i.1 l = _
    rw [ite_eq_left rfl, Matrix.one_apply]
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold thermalStep
  rw [shift_eta]
  rfl

/-- N_{s-1} as the smaller column in `Ends.closure`. -/
theorem numT_low (T₁ : (Fin n → ℂ) → ℂ → ℂ) (B : ∀ ζ : ℝ, Branch c ζ n) (lam : Fin n → ℂ) (ε : ℂ) (ζ : ℝ) (y : ℂ)
    (h1 : T₁ lam y = vacT c lam y) (hn : (B ζ).line (ε, toBeta (weights c) lam) (distinguished c n) = 1) :
    numT c T₁ B (c.s-1) lam ε ζ y = raw c ε (base c (c.w-y) ε + c.eta 0) (fun l => siteU c c.s lam y l + c.eta 0)
      ((B ζ).line (ε, toBeta (weights c) lam)) (distinguished c n) ζ (c.s-2) := by
  have h2 := c.two_le
  have eu : (fun l => siteU c c.s lam y l + c.eta 0) = siteU c (c.s-2) lam y := by
    funext l; unfold siteU shifted; rw [shift_eta, Nat.cast_sub h2]; push_cast; ring
  rw [eu]
  unfold numT
  split_ifs with h
  · obtain h3 : c.s - 2 = 0 := by omega
    rw [h3, raw_none, hn, mul_one, h1]
  · rw [show c.s - 1 - 1 = c.s - 2 by omega]
    congr 1
    unfold base
    rw [Nat.cast_sub (by omega : 1 ≤ c.s)]; push_cast; ring

/-- The scalar in `Ends.closure` is qtm_1(y + sη). -/
theorem vacT_free (lam : Fin n → ℂ) (y : ℂ) : freeValue (siteU c c.s lam y) = vacT c lam (y + c.s * c.eta 0) := by
  have hs : (weights c).s = Complex.sinh := rfl
  unfold freeValue vacT Distinct.ColumnTrace.vacuum
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  unfold Distinct.phi siteU shifted
  rw [hs, shift_eta]
  exact congrArg Complex.sinh (by ring)

/-- Field `last`: the relation for 𝒯_{s+1} of 12_endpoints.tex:146-171, from `Ends.closure` of StringsIX. -/
theorem numT_last (hp : c.p.Coprime c.s) (T₁ : (Fin n → ℂ) → ℂ → ℂ) (B : ∀ ζ : ℝ, Branch c ζ n) (lam : Fin n → ℂ) (ε : ℂ) (ζ : ℝ)
    (y : ℂ) (h1 : ∀ y, T₁ lam y = vacT c lam y) (hw : sector c ((B ζ).line (ε, toBeta (weights c) lam)))
    (hn : (B ζ).line (ε, toBeta (weights c) lam) (distinguished c n) = 1) (hr : orbit c.s (c.eta 0) (c.w-y) ≠ 0) :
    numT c T₁ B (c.s+1) lam ε ζ y / orbit c.s (c.eta 0) (c.w-y) =
      Term.mulR (c.w-y + ((c.s:ℂ)-1) * c.eta 0) ε * (numT c T₁ B (c.s-1) lam ε ζ y / orbit (c.s-2) (c.eta 0) (c.w-y)) +
        (-1)^(c.p*n) * Term.endW c.s (c.eta 0) ((c.s:ℂ)*ζ/2) (c.w-y) ε * T₁ lam (y + c.s * c.eta 0) := by
  have h := closure c hp (c.w-y) hr (siteU c c.s lam y) hw (distinguished c n) ζ ε
  have e1 : numT c T₁ B (c.s+1) lam ε ζ y = raw c ε (base c (c.w-y) ε) (siteU c c.s lam y)
      ((B ζ).line (ε, toBeta (weights c) lam)) (distinguished c n) ζ c.s := by
    have h2 := c.two_le
    unfold numT
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    congr 1
    unfold base; push_cast; ring
  have e2 : quotient c (c.w-y) ε = Term.mulR (c.w-y + ((c.s:ℂ)-1) * c.eta 0) ε := by
    unfold quotient arg0 Term.mulR Raw.phiH
    congr 2; ring
  rw [e1, numT_low c T₁ B lam ε ζ y (h1 y) hn, h1, ← vacT_free, ← e2]
  refine h.trans ?_
  rw [hn, mul_one]
  rfl
end Sites

/-! ### The degree -/

section Degree

/-- F is a Laurent polynomial in e^{y/2} with exponents between -N and N. -/
def Pol (N : ℕ) (F : ℂ → ℂ) : Prop := ∃ P Q : ℂ → ℂ, Lau N (fun _ : ℂ => F) P Q

theorem Pol.congr {N : ℕ} {F G : ℂ → ℂ} (h : Pol N F) (e : ∀ y, G y = F y) : Pol N G := by rwa [show G = F from funext e]

theorem Pol.add {N : ℕ} {F G : ℂ → ℂ} (h : Pol N F) (h' : Pol N G) : Pol N fun y => F y + G y := by
  obtain ⟨P, Q, h⟩ := h; obtain ⟨P', Q', h'⟩ := h'; exact ⟨_, _, h.add h'⟩

theorem Pol.smul {N : ℕ} {F : ℂ → ℂ} (a : ℂ) (h : Pol N F) : Pol N fun y => a * F y := by
  obtain ⟨P, Q, h⟩ := h; exact ⟨_, _, h.smul a⟩

theorem Pol.wide {N : ℕ} {F : ℂ → ℂ} (h : Pol N F) : Pol (N+1) F := by obtain ⟨P, Q, h⟩ := h; exact ⟨_, _, h.wide⟩

theorem Pol.sum {ι : Type} {N : ℕ} (s : Finset ι) {F : ι → ℂ → ℂ} (h : ∀ i ∈ s, Pol N (F i)) : Pol N fun y => ∑ i ∈ s, F i y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Pol.congr ⟨_, _, Lau.zero N⟩ fun y => Finset.sum_empty
  | insert i s hi ih =>
    exact ((h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr fun y =>
      Finset.sum_insert hi

theorem Pol.sinh {N : ℕ} {F : ℂ → ℂ} (u : ℂ) (h : Pol N F) : Pol (N+1) fun y => Complex.sinh (u - y/2) * F y := by
  obtain ⟨P, Q, h⟩ := h
  refine Pol.congr ⟨_, _, Lau.up (F := fun _ => F) (a := fun _ => -Complex.exp (-u)/2) (b := fun _ => Complex.exp u/2)
    continuousAt_const continuousAt_const h⟩ fun y => ?_
  rw [Complex.sinh, sub_eq_add_neg u, Complex.exp_add, show -(u + -(y/2)) = -u + y/2 by ring, Complex.exp_add]
  ring

variable (c : XXZ.StringsIX.Resonance.Model) {n : ℕ}

/-- One factor of the extra site raises the degree by one. -/
theorem step_pol {N : ℕ} {F : ℂ → ℂ} (e v : ℂ) (x o : Bool) (i b : Fin c.s) (h : Pol N F) :
    Pol (N+1) fun y => step c e (v - y/2) x o i b * F y := by
  by_cases hx : x = o
  · subst hx
    by_cases hi : i = b
    · refine (h.sinh (v + e/2 - position c e x i)).congr fun y => ?_
      rw [same, ite_eq_left hi]; congr 2; ring
    · refine (h.smul 0).wide.congr fun y => ?_
      rw [same, ite_eq_right hi]
  · obtain rfl : o = !x := by cases x <;> cases o <;> simp_all
    refine (h.smul (if (levels c x i).val = (levels c x b).val + 1 then Complex.sinh (position c e x i) else 0)).wide.congr
      fun y => ?_
    rw [XXZ.StringsIX.Highest.Ends.flip]

theorem word_pol (e : ℂ) (xs : List Bool) : ∀ (v : ℂ) (j : ℕ) (i l : Fin c.s) {N : ℕ} {F : ℂ → ℂ}, Pol N F →
    Pol (N + xs.length) fun y => word c e false xs (v - y/2) j i l * F y := by
  induction xs with
  | nil =>
    intro v j i l N F h
    exact h.smul ((if j = 0 then (1 : XXZ.StringsIX.Highest.Ends.Mat c.s) else 0) i l)
  | cons x xs ih =>
    intro v j i l N F h
    have k (o : Bool) (j : ℕ) : Pol (N + xs.length + 1) fun y =>
        (step c e (v - y/2) x o * word c e false xs (v - y/2 + c.eta 0) j) i l * F y := by
      refine (Pol.sum Finset.univ fun b _ => step_pol c e v x o i b (ih (v + c.eta 0) j b l h)).congr fun y => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show v - y/2 + c.eta 0 = v + c.eta 0 - y/2 by ring, mul_assoc]
    rw [List.length_cons, ← add_assoc]
    by_cases hj : j = 0
    · refine (k false j).congr fun y => ?_
      rw [word_cons, act, ite_eq_left hj, add_zero]
    · refine ((k false j).add (k (!false) (j-1))).congr fun y => ?_
      rw [word_cons, act, ite_eq_right hj, Matrix.add_apply, add_mul]

theorem thermal_pol (m k : ℕ) (lam : Fin n → ℂ) (w : Vec c n) (l : Fin c.s) (j : ℕ) (x : Sites n → Bool) :
    Pol (2*n) fun y => thermalStep c m k (siteU c m lam y) w l j x := by
  obtain ⟨κ, κ', h⟩ := ordered_lau (Λ := ℂ) (ξ := fun _ => shift (weights c) (toBeta (weights c) lam)) (w := fun _ x => w (l,x))
    (fun _ => continuousAt_const) (fun _ => continuousAt_const) m (c.eta 0) k (pairs n) j x
  rw [pairs_length] at h
  refine Pol.congr ⟨_, _, h⟩ fun y => ?_
  unfold thermalStep siteU shifted
  rw [shift_eta]

theorem raw_pol (e v : ℂ) (m : ℕ) (lam : Fin n → ℂ) (w : Vec c n) (i : Space c n) (ζ : ℝ) :
    Pol (2*n+m) fun y => raw c e (v - y/2) (siteU c m lam y) w i ζ m := by
  unfold raw close
  refine Pol.smul _ (Pol.sum _ fun k hk => Pol.smul _ (Pol.sum _ fun j _ => Pol.sum _ fun l _ => ?_))
  have h := word_pol c e (basis (m-k) k) v j i.1 l (thermal_pol c m k lam w l j i.2)
  have hk := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  have e : (basis (m-k) k).length = m := by
    unfold basis; rw [List.length_append, List.length_replicate, List.length_replicate, Nat.sub_add_cancel hk]
  rwa [e] at h

/-- The coefficients of a family of Laurent polynomials are finite sums of values, so they are differentiable in the parameter. -/
theorem coeff_diff {N : ℕ} {F : ℂ → ℂ → ℂ} (h : ∀ ε, Pol N (F ε)) (hd : ∀ y, DifferentiableAt ℂ (fun ε => F ε y) 0) :
    ∃ C : ℤ → ℂ → ℂ, (∀ m, DifferentiableAt ℂ (C m) 0) ∧
      ∀ ε y, F ε y = ∑ m ∈ Finset.Icc (-N:ℤ) N, C m ε * Complex.exp (m * y / 2) := by
  set K : ℕ := 2*N+1 with hK
  have hK0 : (K:ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have orth : ∀ r : ℤ, |r| < K →
      ∑ k ∈ Finset.range K, Complex.exp (r * (4*π*Complex.I*k/K) / 2) = if r = 0 then (K:ℂ) else 0 := by
    intro r hr
    split_ifs with h0
    · subst h0; simp
    · have e : ∀ k : ℕ, Complex.exp (r * (4*π*Complex.I*k/K) / 2) = Complex.exp (2*π*Complex.I*r/K) ^ k := fun k => by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      have h1 : Complex.exp (2*π*Complex.I*r/K) ≠ 1 := fun h1 => by
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
        have h2 : (r:ℂ) = m * K := by
          have h3 : (2*π*Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
          field_simp at hm
          exact mul_left_cancel₀ h3 (by linear_combination (2*π*Complex.I) * hm)
        have h4 : r = m * K := by exact_mod_cast h2
        rcases eq_or_ne m 0 with rfl | hm0
        · exact h0 (by rw [h4, zero_mul])
        · have h5 : (1:ℤ) ≤ |m| := Int.one_le_abs hm0
          rw [h4, abs_mul, Nat.abs_cast] at hr
          nlinarith [Int.natCast_nonneg K]
      rw [Finset.sum_congr rfl fun k _ => e k, geom_sum_eq h1, ← Complex.exp_nat_mul,
        show (K:ℂ) * (2*π*Complex.I*r/K) = r * (2*π*Complex.I) by field_simp, Complex.exp_int_mul_two_pi_mul_I, sub_self,
        zero_div]
  refine ⟨fun m ε => (∑ k ∈ Finset.range K, F ε (4*π*Complex.I*k/K) * Complex.exp (-(m * (4*π*Complex.I*k/K) / 2))) / K,
    fun m => (DifferentiableAt.fun_sum fun k _ => (hd _).mul_const _).div_const _, fun ε y => ?_⟩
  obtain ⟨P, Q, C, -, -, -, -, hC⟩ := h ε
  have hC : ∀ y, F ε y = ∑ m ∈ Finset.Icc (-N:ℤ) N, C m 0 * Complex.exp (m * y / 2) := hC 0
  rw [hC y]
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  rw [eq_div_iff hK0]
  symm
  calc ∑ k ∈ Finset.range K, F ε (4*π*Complex.I*k/K) * Complex.exp (-(m * (4*π*Complex.I*k/K) / 2))
      = ∑ m' ∈ Finset.Icc (-N:ℤ) N, C m' 0 * ∑ k ∈ Finset.range K, Complex.exp ((m'-m : ℤ) * (4*π*Complex.I*k/K) / 2) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hC, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
    _ = C m 0 * K := by
        rw [Finset.sum_eq_single m]
        · rw [orth _ (by simp [hK]), ite_eq_left (sub_self m)]
        · intro m' hm' hne
          have h1 := Finset.mem_Icc.1 hm; have h2 := Finset.mem_Icc.1 hm'
          rw [orth _ (by rw [abs_lt, hK]; push_cast; omega), ite_eq_right (sub_ne_zero.2 hne), mul_zero]
        · intro h; exact absurd hm h

/-- Field `degree`: N_D is a Laurent polynomial in e^{y/2} of degree 2n+D-1 with coefficients that are differentiable at ε = 0. -/
theorem numT_degree (T₁ : (Fin n → ℂ) → ℂ → ℂ) (B : ∀ ζ : ℝ, Branch c ζ n) (lam : Fin n → ℂ) (ζ : ℝ) {D : ℕ} (hD : 2 ≤ D)
    (hw : ∀ i, DifferentiableAt ℂ (fun ε : ℂ => (B ζ).line (ε, toBeta (weights c) lam) i) 0) :
    ∃ C : ℤ → ℂ → ℂ, (∀ m, DifferentiableAt ℂ (C m) 0) ∧ ∀ ε y, numT c T₁ B D lam ε ζ y =
      ∑ m ∈ Finset.Icc (-(2 * n + D - 1 : ℕ) : ℤ) (2 * n + D - 1 : ℕ), C m ε * Complex.exp (m * y / 2) := by
  refine coeff_diff (F := fun ε y => numT c T₁ B D lam ε ζ y) (fun ε => ?_) fun y => ?_
  · rw [show 2*n+D-1 = 2*n+(D-1) by omega]
    refine (raw_pol c ε ((c.w - ((D:ℂ)-2) * c.eta 0 - ε)/2) (D-1) lam ((B ζ).line (ε, toBeta (weights c) lam)) (distinguished c n)
      ζ).congr fun y => ?_
    unfold numT
    rw [ite_eq_right (by omega)]
    congr 1; ring
  · unfold numT
    simp only [ite_eq_right (show D ≠ 1 by omega)]
    exact raw_diff c (D-1) _ _ hw _ (by fun_prop) _ ζ
end Degree

/-! ### (3.24) and the assembly -/

section Assemble
variable {n : ℕ} {c : XXZ.StringsIX.Resonance.Model} {α x₀ z : ℝ} {J : ℕ}

/-- **(3.24) for the column with n temperature pairs and the extra site of highest weight ε/2**, without denominators, r = w - y:
N_D(y-η) N_2(y+(D-1)η) = N_{D+1}(y) 𝒯_1(y+(D-2)η) + φ(r-(D-1)η-ε) φ(r-(D-3)η) N_{D-1}(y-2η) 𝒯_1(y+Dη). -/
def Three (c : XXZ.StringsIX.Resonance.Model) (T₁ : (Fin n → ℂ) → ℂ → ℂ) (B : ∀ ζ : ℝ, Branch c ζ n) (lam : Fin n → ℂ) (ε : ℂ)
    (ζ : ℝ) (D : ℕ) (y : ℂ) : Prop :=
  numT c T₁ B D lam ε ζ (y - c.eta 0) * numT c T₁ B 2 lam ε ζ (y + ((D:ℂ)-1) * c.eta 0) =
    numT c T₁ B (D+1) lam ε ζ y * T₁ lam (y + ((D:ℂ)-2) * c.eta 0) +
      Raw.phiH (c.w - y - ((D:ℂ)-1) * c.eta 0 - ε) * Raw.phiH (c.w - y - ((D:ℂ)-3) * c.eta 0) *
        numT c T₁ B (D-1) lam ε ζ (y - 2 * c.eta 0) * T₁ lam (y + D * c.eta 0)

/-- Field `first`. -/
theorem numT_one (T₁ : (Fin n → ℂ) → ℂ → ℂ) (B : ∀ ζ : ℝ, Branch c ζ n) (lam : Fin n → ℂ) (ε : ℂ) (ζ : ℝ) (y : ℂ) :
    numT c T₁ B 1 lam ε ζ y = T₁ lam y := by unfold numT; exact ite_eq_left rfl

/-- The denominators of the extra site in (3.24). -/
theorem exD_split {D : ℕ} (hD : 2 ≤ D) (y : ℂ) :
    Term.exD α x₀ (D+1) y = Term.exD α x₀ D (y - etaP α) * Term.exD α x₀ 2 (y + ((D:ℂ)-1) * etaP α) ∧
      Term.exD α x₀ (D+1) y = Raw.phiH (x₀ + π * Complex.I - y - ((D:ℂ)-1) * etaP α) *
        Raw.phiH (x₀ + π * Complex.I - y - ((D:ℂ)-3) * etaP α) * Term.exD α x₀ (D-1) (y - 2 * etaP α) := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k+2 := ⟨D-2, by omega⟩
  set η := etaP α
  set a : ℂ := (x₀ + π * Complex.I - y - ((k:ℂ)+1) * η)/2 with ha
  have e0 : Term.exD α x₀ (k+2+1) y = Complex.sinh a * (Complex.sinh (a+η) * seg η (a+η+η) k) := by
    rw [exD_orbit, ← product, ← seg_first, ← seg_first]
    congr 1; rw [ha]; push_cast; ring
  have e1 : Term.exD α x₀ (k+2) (y - η) = Complex.sinh (a+η) * seg η (a+η+η) k := by
    rw [exD_orbit, ← product, ← seg_first]
    congr 1; rw [ha]; push_cast; ring
  have e2 : Term.exD α x₀ 2 (y + (((k+2:ℕ):ℂ)-1) * η) = Complex.sinh a := by
    rw [exD_orbit, ← product]
    unfold seg
    rw [Finset.prod_range_one]
    congr 1; rw [ha]; push_cast; ring
  have e3 : Term.exD α x₀ (k+2-1) (y - 2 * η) = seg η (a+η+η) k := by
    rw [show k+2-1 = k+1 by omega, exD_orbit, ← product]
    congr 1; rw [ha]; ring
  have e4 : Raw.phiH (x₀ + π * Complex.I - y - (((k+2:ℕ):ℂ)-1) * η) = Complex.sinh a := by
    unfold Raw.phiH; congr 1; rw [ha]; push_cast; ring
  have e5 : Raw.phiH (x₀ + π * Complex.I - y - (((k+2:ℕ):ℂ)-3) * η) = Complex.sinh (a+η) := by
    unfold Raw.phiH; congr 1; rw [ha]; push_cast; ring
  rw [e0, e1, e2, e3, e4, e5]
  constructor <;> ring

/-- Field `three`: (3.24) for the quotients 𝒯_D = N_D / (denominator of the extra site), from `Three`. -/
theorem Three.calT {T₁ : (Fin n → ℂ) → ℂ → ℂ} {B : ∀ ζ : ℝ, Branch c ζ n} {lam : Fin n → ℂ} {ε : ℂ} {ζ : ℝ} {D : ℕ} {y : ℂ}
    (h : Three c T₁ B lam ε ζ D y) (hw : c.w = x₀ + π * Complex.I) (he : c.eta 0 = etaP α) (hD : 2 ≤ D) (hy : Term.offW α x₀ y) :
    Term.calT α x₀ (numT c T₁ B) D lam ζ ε (y - etaP α) * Term.calT α x₀ (numT c T₁ B) 2 lam ζ ε (y + ((D:ℂ) - 1) * etaP α) =
      Term.calT α x₀ (numT c T₁ B) (D+1) lam ζ ε y * Term.calT α x₀ (numT c T₁ B) 1 lam ζ ε (y + ((D:ℂ) - 2) * etaP α) +
        Term.mulR (x₀ + π * Complex.I - y - ((D:ℂ) - 1) * etaP α) ε *
          Term.calT α x₀ (numT c T₁ B) (D-1) lam ζ ε (y - 2 * etaP α) *
            Term.calT α x₀ (numT c T₁ B) 1 lam ζ ε (y + D * etaP α) := by
  unfold Three at h
  rw [hw, he] at h
  obtain ⟨h1, h2⟩ := exD_split (α := α) (x₀ := x₀) hD y
  have h0 := hy.exD_ne (D+1)
  have h3 := h0; rw [h1] at h3
  have h4 := h0; rw [h2] at h4
  have a1 := left_ne_zero_of_mul h3; have a2 := right_ne_zero_of_mul h3
  have a3 := right_ne_zero_of_mul h4; have a4 := left_ne_zero_of_mul (left_ne_zero_of_mul h4)
  unfold Term.calT Term.mulR
  rw [Term.exD_one, Term.exD_one, div_one, div_one, numT_one, numT_one, div_mul_div_comm, ← h1, h, add_div, mul_div_right_comm]
  congr 1
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_div_iff h0 (mul_ne_zero a4 a3), h2]
  ring

/-- The angles c.t and pπ/s are equal, and the two columns agree. -/
theorem colT_congr {t t' : ℝ} (h : t = t') (hW : Physical (Q.hyperbolic t)) (hw : (Q.hyperbolic t).s (Q.hyperbolic t).η ≠ 0)
    (hW' : Physical (Q.hyperbolic t')) (hw' : (Q.hyperbolic t').s (Q.hyperbolic t').η ≠ 0) (z : ℝ) (n : ℕ) :
    colT hW hw z n = colT hW' hw' z n := by subst h; rfl

/-- `FusionP` on a smaller neighbourhood. -/
theorem fusion_mono {ι : Type} [Fintype ι] {p : ℕ} {k : ι → ℕ} {y₀ : ι → ℝ} {U V : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}
    (h : FusionP α J p z k y₀ U T Tr) (hV : V ∈ 𝓝 0) (hVU : V ⊆ U) : FusionP α J p z k y₀ V T Tr where
  nhds := hV
  first lam hl := h.first lam (hVU hl)
  fusion lam hl := h.fusion lam (hVU hl)
  closing lam hl := h.closing lam (hVU hl)
  period lam hl := h.period lam (hVU hl)
  reduced lam hl := h.reduced lam (hVU hl)
  entire lam hl := h.entire lam (hVU hl)
  vacuum := h.vacuum
  degree D hD := by
    obtain ⟨C, c1, c2⟩ := h.degree D hD
    exact ⟨C, c1, fun lam hl => c2 lam (hVU hl)⟩

/-- What holds on the continued line near λ = 0. -/
theorem line_good (v : Branch c z n) : ∀ᶠ b in 𝓝 (0 : Variables n),
    v.top b = (thermal (shift_physical c) (shift_nonzero c) z n).w b ∧
      (∀ i, DifferentiableAt ℂ (fun ε : ℂ => v.line (ε,b) i) 0) ∧
        ∀ᶠ ε in 𝓝 (0:ℂ), sector c (v.line (ε,b)) ∧ v.line (ε,b) (distinguished c n) = 1 := by
  have h1 : Tendsto (fun b : Variables n => ((0:ℂ),b)) (𝓝 0) (𝓝 (0 : Param n)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have h2 := ((v.sector).and v.selected).eventually_nhds
  filter_upwards [v.agree, h1.eventually v.regular.eventually_analyticAt, h1.eventually h2] with b a1 a2 a3
  refine ⟨a1, fun i => ?_, ?_⟩
  · have a4 : DifferentiableAt ℂ (fun ε : ℂ => ((ε,b) : Param n)) 0 := by fun_prop
    exact differentiableAt_pi.1 (DifferentiableAt.comp (g := v.line) (0:ℂ) a2.differentiableAt a4) i
  · have a4 : Tendsto (fun ε : ℂ => ((ε,b) : Param n)) (𝓝 0) (𝓝 (0,b)) := tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (a4.eventually a3).mono fun ε h => ⟨h.1, h.2.normalized⟩

/-- The points λ at which all scalar identities are used. -/
structure Good (c : XXZ.StringsIX.Resonance.Model) (z : ℝ) (B : ∀ ζ : ℝ, Branch c ζ n) (lam : Fin n → ℂ) : Prop where
  line : ∀ ζ, ζ = z ∨ ζ = -z →
    (B ζ).top (toBeta (weights c) lam) = (thermal (shift_physical c) (shift_nonzero c) ζ n).w (toBeta (weights c) lam) ∧
      (∀ i, DifferentiableAt ℂ (fun ε : ℂ => (B ζ).line (ε, toBeta (weights c) lam) i) 0) ∧
        ∀ᶠ ε in 𝓝 (0:ℂ), sector c ((B ζ).line (ε, toBeta (weights c) lam)) ∧
          (B ζ).line (ε, toBeta (weights c) lam) (distinguished c n) = 1
  first : ∀ y, qtm c z n 1 lam y = vacT c lam y
  even : ∀ (m : ℕ) (y : ℂ), qtm c z n (m+1) lam y = qtm c (-z) n (m+1) lam y
  three : ∀ ζ, ζ = z ∨ ζ = -z → ∀ D : ℕ, 2 ≤ D → ∀ y, ∀ᶠ ε in 𝓝 (0:ℂ), Three c (qtm c z n 1) B lam ε ζ D y

/-- **The scalar identities `TermData` of the finite chain from (3.24).** -/
theorem termData_of_three (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J) (hp : c.p.Coprime c.s) (hw : c.w = x₀ + π * Complex.I)
    (B : ∀ ζ : ℝ, Branch c ζ n)
    (h3 : ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), ∀ ζ, ζ = z ∨ ζ = -z → ∀ D : ℕ, 2 ≤ D → ∀ y, ∀ᶠ ε in 𝓝 (0:ℂ),
      Three c (qtm c z n 1) B lam ε ζ D y) :
    ∃ U, Term.TermData α J c.p z x₀ n U (qtm c z n) (redT n (qtm c z n)) (numT c (qtm c z n 1) B) := by
  have h2 := c.two_le
  have he : c.eta 0 = etaP α := by
    rw [← shift_eta]
    change Complex.I * (c.t:ℂ) = ((π*α:ℝ):ℂ) * Complex.I
    rw [hα, mul_comm]
  let a : Angle := ⟨c.p, c.s, by omega, hp⟩
  have hs0 : (c.s:ℝ) ≠ 0 := by exact_mod_cast c.hs.ne'
  have ha : a.t = c.t := by
    change (c.p:ℝ) * π / c.s = c.t
    rw [← c.hp, mul_div_cancel_left₀ _ hs0]
  obtain ⟨U, hU⟩ := fusionP a hsJ.symm (ha.trans hα) z n
  rw [colT_congr ha (Physical.sinh a.t) a.nonzero (shift_physical c) (shift_nonzero c)] at hU
  have hb : Tendsto (fun lam : Fin n → ℂ => toBeta (weights c) lam) (𝓝 0) (𝓝 0) := by
    have := (toBeta_analytic (W := weights c) n 0).continuousAt.tendsto; rwa [toBeta_zero] at this
  have hgood : ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), Good c z B lam := by
    filter_upwards [hb.eventually (line_good (B z)), hb.eventually (line_good (B (-z))),
      hb.eventually (thermal (shift_physical c) (shift_nonzero c) z n).line,
      hb.eventually (XXZ.StringsIX.Highest.Reversal.even (shift_physical c) (shift_nonzero c) z n), h3] with lam g1 g2 g3 g4 g5
    refine ⟨fun ζ hζ => ?_, fun y => g3.one y, g4, g5⟩
    rcases hζ with rfl | rfl
    exacts [g1, g2]
  have E : ∀ (m : ℕ) (y : ℂ), Term.exD α x₀ (m+1) y = orbit m (c.eta 0) (c.w-y) := fun m y => by rw [exD_orbit, he, hw]
  have E2 : ∀ y : ℂ, Term.exD α x₀ 2 (y + 2 * π * Complex.I) = - Term.exD α x₀ 2 y := fun y => by
    rw [E 1, E 1]
    unfold orbit
    rw [Finset.prod_range_one, Finset.prod_range_one, ← sinh_flip]
    congr 1; ring
  refine ⟨U ∩ {lam | Good c z B lam}, ?_⟩
  exact {
    base := fusion_mono hU (inter_mem hU.nhds hgood) inter_subset_left
    first := fun lam _ ε ζ y => numT_one _ _ _ _ _ _
    even := fun lam hl ζ hζ D hD y hy => by
      obtain ⟨m, rfl⟩ : ∃ m, D = m+1 := ⟨D-1, by omega⟩
      have h0 := hy.exD_ne (m+1)
      rw [E] at h0
      unfold Term.calT
      rw [numT_zero c _ B lam ζ (hl.2.line ζ hζ).1 (by omega) y, E, mul_div_cancel_left₀ _ h0]
      rcases hζ with rfl | rfl
      · rfl
      · exact (hl.2.even m y).symm
    three := fun lam hl ζ hζ D hD y hy => (hl.2.three ζ hζ D hD y).mono fun ε h => h.calT hw he hD hy
    last := fun lam hl ζ hζ y hy => by
      have hr := hy.exD_ne (c.s+1)
      rw [E] at hr
      filter_upwards [(hl.2.line ζ hζ).2.2] with ε hε
      have h := numT_last c hp (qtm c z n 1) B lam ε ζ y hl.2.first hε.1 hε.2 hr
      have e1 : ((c.s * ζ / 2 : ℝ) : ℂ) = (c.s:ℂ) * ζ / 2 := by push_cast; ring
      unfold Term.calT epsS
      rw [← hsJ, ← he, ← hw, downS_one, e1, E, show c.s - 1 = c.s - 2 + 1 by omega, E, ← show c.s - 1 = c.s - 2 + 1 by omega]
      exact h
    period := fun lam _ ζ _ y _ => Eventually.of_forall fun ε => by
      unfold Term.calT; rw [numT_period, E2, neg_div_neg_eq]
    degree := fun lam hl ζ hζ D hD => by
      obtain ⟨C, c1, c2⟩ := numT_degree c (qtm c z n 1) B lam ζ hD (hl.2.line ζ hζ).2.1
      exact ⟨C, c1, Eventually.of_forall c2⟩ }

/-- qtm_1 is the product over the temperature sites near λ = 0. -/
theorem qtm_vac (c : XXZ.StringsIX.Resonance.Model) (z : ℝ) (n : ℕ) :
    ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), ∀ y, qtm c z n 1 lam y = vacT c lam y := by
  have hb : Tendsto (fun lam : Fin n → ℂ => toBeta (weights c) lam) (𝓝 0) (𝓝 0) := by
    have := (toBeta_analytic (W := weights c) n 0).continuousAt.tendsto; rwa [toBeta_zero] at this
  exact (hb.eventually (thermal (shift_physical c) (shift_nonzero c) z n).line).mono fun lam h y => h.one y
end Assemble

#print axioms numT_zero
#print axioms numT_last
#print axioms numT_degree
#print axioms termData_of_three
end XXZ.AnnalsGibbs.TBA.Bridge.Rows
end
