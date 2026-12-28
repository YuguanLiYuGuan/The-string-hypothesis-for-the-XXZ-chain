import XXZ.PhaseThreePrimitiveRealize

/-! Recognition of the first nonzero coefficient from a single sequence
of nonzero specializations tending to zero. -/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37

structure Frame (n : ℕ) where
  η : ℝ
  line : Word n → Line n
  eta_eq : ∀ j, (line j).η = η
  basis : Module.Basis (Word n) ℂ (Word n → ℂ)
  v_eq : ∀ j, (line j).v = basis j

def Frame.q {n : ℕ} (p : Frame n) : ℂ := Complex.exp (-(p.η:ℂ))

theorem Frame.q_eq {n : ℕ} (p : Frame n) (j : Word n) : (p.line j).q = p.q := by
  rw [Line.q,p.eta_eq,Frame.q]

theorem Frame.q_ne {n : ℕ} (p : Frame n) : p.q ≠ 0 := Complex.exp_ne_zero _

theorem frame_exists (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ p : Frame n, p.η = η := by
  obtain ⟨l,h,v,hv⟩ := lines_exist n hη
  exact ⟨⟨η,l,h,v,hv⟩,rfl⟩

/-- A prescribed weighting of the columns produces this limit table. -/
def WeightedLimit {n : ℕ} (p : ℕ → Frame n) (W : Word n → ℤ)
    (f : Word n → Line n → ℂ) (V : Sq n ℂ) : Prop :=
  ∀ a b, Tendsto (fun i => ((p i).line b).q ^ W b * f a ((p i).line b))
    atTop (𝓝 (V a b))

variable {ι : Type*} {l : Filter ι} {q : ι → ℂ}

theorem limit_trailing (P : ℤ[X]) (hq : Tendsto q l (𝓝 0)) (hn : ∀ i, q i ≠ 0) :
    Tendsto (fun i => numericC (q i) P / (q i)^P.natTrailingDegree)
      l (𝓝 (P.trailingCoeff : ℂ)) := by
  have hd : X^P.natTrailingDegree ∣ P :=
    X_pow_dvd_iff.mpr fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h
  obtain ⟨R,hR⟩ := hd
  have ht : P.trailingCoeff = R.coeff 0 := by
    change P.coeff P.natTrailingDegree = _
    conv_lhs => lhs; rw [hR]
    simpa only [zero_add] using coeff_X_pow_mul R P.natTrailingDegree 0
  have h := ((R.map (Int.castRingHom ℂ)).continuous.tendsto 0).comp hq
  rw [← coeff_zero_eq_eval_zero, coeff_map, Int.coe_castRingHom, ← ht] at h
  apply h.congr'
  filter_upwards with i
  rw [Function.comp_apply, eval_map]
  conv_rhs => lhs; rw [hR, map_mul, map_pow, numericC_X]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (hn i))]
  rfl

private theorem index_ge [l.NeBot] {f : ι → ℂ} {c d : ℂ} {a b : ℕ}
    (hq : Tendsto q l (𝓝 0)) (hn : ∀ i, q i ≠ 0)
    (hc : c ≠ 0) (ha : Tendsto (fun i => f i / (q i)^a) l (𝓝 c))
    (hb : Tendsto (fun i => f i / (q i)^b) l (𝓝 d)) : b ≤ a := by
  by_contra! h
  have he := hb.mul (hq.pow (b-a))
  rw [zero_pow (show b-a ≠ 0 by omega),mul_zero] at he
  apply hc
  refine tendsto_nhds_unique ha (he.congr' ?_)
  filter_upwards with i
  have hq' := hn i
  rw [show q i ^ b = q i ^ a * q i ^ (b-a) by
    rw [← pow_add, Nat.add_sub_of_le h.le]]
  field_simp

theorem trailing_of_limit [l.NeBot] {P : ℤ[X]} {c : ℂ} {d : ℕ}
    (hq : Tendsto q l (𝓝 0)) (hn : ∀ i, q i ≠ 0)
    (hc : c ≠ 0) (hl : Tendsto (fun i => numericC (q i) P / (q i)^d) l (𝓝 c)) :
    P ≠ 0 ∧ P.natTrailingDegree = d ∧ (P.trailingCoeff : ℂ) = c := by
  have hp : P ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_div] at hl
    exact hc (tendsto_nhds_unique hl tendsto_const_nhds)
  have ht := limit_trailing P hq hn
  have hne : (P.trailingCoeff : ℂ) ≠ 0 := by exact_mod_cast trailingCoeff_ne_zero.mpr hp
  have hd := le_antisymm (index_ge hq hn hc hl ht) (index_ge hq hn hne ht hl)
  subst d
  exact ⟨hp,rfl,tendsto_nhds_unique ht hl⟩

end XXZ.Step61.Fixed.Comparison
