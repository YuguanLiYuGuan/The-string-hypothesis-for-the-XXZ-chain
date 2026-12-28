import XXZ.PhaseThreeSaturatedFrame
import XXZ.PhaseThreeFreeProjection

/-! Step 61 §4, real centres. The polynomial pencil used to
separate the columns is in the saturated order after extension of
scalars. Members of the original order are diagonalized on the same
neighbourhood, including when some of their values agree. -/
noncomputable section
open Polynomial Matrix Filter Finset
open scoped Classical Topology
namespace XXZ.Step61.RealPoint
open Step33 Step34 Step37 Step60.Direct Step60.Free Arithmetic.Axis Fixed Fixed.Comparison

variable {n : ℕ}

def value (P : Sq n ℚ[X]) (z : ℂ) := P.map (eval₂RingHom (algebraMap ℚ ℂ) z)

theorem analytic (P : Sq n ℚ[X]) (a : ℂ) : Entry (value P) a := by
  intro i j
  change AnalyticAt ℂ (fun z => eval₂ (algebraMap ℚ ℂ) z (P i j)) a
  simp_rw [←eval_map,←coe_aeval_eq_eval]
  exact analyticAt_id.aeval_polynomial _

theorem value_real (P : Sq n ℚ[X]) (x : ℝ) :
    value P (x:ℂ) = toComplex (P.map (eval₂RingHom (algebraMap ℚ ℝ) x)) := by
  apply Matrix.ext
  intro i j
  change eval₂ (algebraMap ℚ ℂ) (x:ℂ) (P i j) =
    Complex.ofRealHom (eval₂ (algebraMap ℚ ℝ) x (P i j))
  rw [←eval_map (p:=P i j) (f:=algebraMap ℚ ℝ),
    ←eval₂_at_apply,eval₂_map,show Complex.ofRealHom.comp (algebraMap ℚ ℝ) =
      algebraMap ℚ ℂ from Subsingleton.elim _ _]
  rfl

theorem real_action {U : Mat n} {P : Sq n ℚ[X]} {b : Word n → ℝ} {x : ℝ}
    (h : P.map (eval₂RingHom (algebraMap ℚ ℝ) x) * U = U*diagonal b) :
    value P (x:ℂ) * toComplex U = toComplex U * diagonal (fun i => (b i:ℂ)) := by
  rw [value_real]
  unfold toComplex
  rw [←Matrix.map_mul,h,Matrix.map_mul]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j; simp
  · simp [h]

theorem separates {x : ℝ} {U : Mat n} (h : SaturatedFrame x U) :
    ∃ (M : ℂ → Sq n ℂ) (b : Word n → ℂ), Entry M (x:ℂ) ∧
      M (x:ℂ) * toComplex U = toComplex U * diagonal b ∧ Function.Injective b ∧
      ∀ z (P : Sq n ℚ[X]), P ∈ order n → M z * value P z = value P z * M z := by
  obtain ⟨v,hv,he⟩ := h
  let E := Fintype.equivFin (Word n)
  let w (i : Word n) (l : Fin (Fintype.card (Word n))) := (v (E.symm l) i : ℂ)
  obtain ⟨t,ht⟩ := Step64.Disc.finite_separation w
  let a := rb_basis n (fullRank_all n)
  let M (z : ℂ) := ∑ l, t^l.val • value (a (E.symm l)).val z
  let b (i : Word n) := ∑ l, t^l.val * w i l
  refine ⟨M,b,?_,?_,?_,?_⟩
  · intro i j
    simp only [M,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (analytic _ _ i j)
  · unfold M
    rw [Matrix.sum_mul]
    apply Matrix.ext
    intro i j
    rw [Matrix.sum_apply,mul_diagonal]
    unfold b
    rw [Finset.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_mul,real_action (he (E.symm l)),Matrix.smul_apply,mul_diagonal,smul_eq_mul]
    unfold w
    ring
  · intro i j eq
    have hh := ht i j eq
    by_contra hne
    obtain ⟨l,hl⟩ := obs_separate v hv hne
    have heq := congrFun hh (E l)
    simp only [w,Equiv.symm_apply_apply,Complex.ofReal_inj] at heq
    exact hl heq
  · intro z P hp
    unfold M
    rw [Matrix.sum_mul,Matrix.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_mul,Matrix.mul_smul]
    unfold value
    rw [←Matrix.map_mul,←Matrix.map_mul,order_commute n (coeffCommute_all n)
      (a (E.symm l)).property hp]

theorem continue_frame {x : ℝ} {U : Mat n} (hu : Uᵀ * U = 1) (h : SaturatedFrame x U) :
    ∃ W : ℂ → Sq n ℂ, Entry W (x:ℂ) ∧ W (x:ℂ) = toComplex U ∧
      (∀ P ∈ order n, ∀ i, AnalyticAt ℂ (fun z => eigen (toComplex U) W (value P) z i) (x:ℂ)) ∧
      ∀ᶠ z in 𝓝 (x:ℂ), IsUnit (W z).det ∧ ∀ P ∈ order n,
        value P z * W z = W z * diagonal (eigen (toComplex U) W (value P) z) := by
  obtain ⟨M,b,ha,he,hi,hc⟩ := separates h
  have hh := orthog_complex hu
  obtain ⟨W,hw,hw0,hw'⟩ := matrix_branch ha hh he hi
  have hdiag : ∀ᶠ z in 𝓝 (x:ℂ), IsUnit (W z).det ∧ ∀ P ∈ order n, ∃ e,
      value P z * W z = W z * diagonal e := by
    filter_upwards [hw'] with z hz
    obtain ⟨e,hs,hm⟩ := hz.2
    exact ⟨hz.1,fun P hp => ⟨_,diagonalizes hz.1 hs hm (hc z P hp)⟩⟩
  refine ⟨W,hw,hw0,fun P hp => (common hh hw hw0 (analytic P _) (hdiag.mono
    (fun _ hz => hz.2 P hp))).1,?_⟩
  have hn (i : Word n) : ∀ᶠ z in 𝓝 (x:ℂ), ((toComplex U)ᵀ * W z) i i ≠ 0 := by
    have c : Entry (fun _ => (toComplex U)ᵀ) (x:ℂ) := fun _ _ => analyticAt_const
    exact (c.mul hw i i).continuousAt.eventually_ne (by change ((toComplex U)ᵀ * W (x:ℂ)) i i ≠ 0; rw [hw0,hh]; simp)
  filter_upwards [hdiag,eventually_all.mpr hn] with z hz hnz
  refine ⟨hz.1,?_⟩
  intro P hP
  obtain ⟨e,he⟩ := hz.2 P hP
  have eq : eigen (toComplex U) W (value P) z = e := by
    funext i
    rw [eigen,Matrix.mul_assoc,he,←Matrix.mul_assoc,mul_diagonal,mul_div_cancel_left₀ _ (hnz i)]
  rw [eq,he]

end XXZ.Step61.RealPoint

