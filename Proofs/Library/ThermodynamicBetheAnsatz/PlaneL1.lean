import AnnalsGibbs.ClaudeTBAPlaneEnt

/-!
Uniqueness of the densities of an infinite table in the class of competitors.  The elimination
does not increase masses, and by (4.38) the input from beyond an interchange has vanishing mass.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA

/-! ### Masses in the elimination -/

namespace Rows
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E]
  [NormedSpace ℝ E] [CompleteSpace E] {J : ℕ}

/-- A positive functional that the operators of the rows do not increase. -/
structure Mass (R : Rows E J) (Λ : E →L[ℝ] ℝ) : Prop where
  pos : ∀ f, 0 ≤ f → 0 ≤ Λ f
  s_le : ∀ j f, 0 ≤ f → Λ (R.s j f) ≤ 1/2 * Λ f
  V_le : ∀ j f, 0 ≤ f → Λ (R.V j f) ≤ Λ f
  q_le : ∀ j f, 0 ≤ f → Λ (R.q j f) ≤ Λ f
  P_le : ∀ f, 0 ≤ f → Λ (R.P₀ f) ≤ 1/2 * Λ f

namespace Mass
variable {R : Rows E J} {Λ : E →L[ℝ] ℝ} (M : R.Mass Λ)
include M

theorem mono {f g : E} (h : f ≤ g) : Λ f ≤ Λ g := by
  have := M.pos _ (sub_nonneg.2 h)
  rw [map_sub] at this; linarith

theorem P_mass : ∀ k j, 1 ≤ j → j + k = J → ∀ f, 0 ≤ f → Λ (R.P k j f) ≤ 1/2 * Λ f
  | 0, _, _, _, f, hf => M.P_le f hf
  | k+1, j, hj, h, f, hf => by
    have h1 := (R.invariants (k+1) j hj h).2.2.2.2 (by omega)
    refine (M.mono (Pos.apply_le h1 hf)).trans ?_
    refine (M.s_le (j+1) _ (R.V_pos _ f hf)).trans ?_
    linarith [M.V_le (j+1) f hf]

theorem geo_mass {k j : ℕ} (hj : 1 ≤ j) (h : j + k = J) {f : E} (hf : 0 ≤ f) :
    0 ≤ geo (R.q j * R.P k j) f ∧ Λ (geo (R.q j * R.P k j) f) ≤ 2 * Λ f := by
  have hn := R.norm_qP hj h
  have hP := (R.invariants k j hj h).1
  have h1 := geo_pos ((R.q_pos j).mul hP) hn f hf
  refine ⟨h1, ?_⟩
  have h2 := congrArg Λ (geo_eq hn f)
  rw [map_add] at h2
  have h3 : Λ ((R.q j * R.P k j) (geo (R.q j * R.P k j) f)) ≤
      1/2 * Λ (geo (R.q j * R.P k j) f) :=
    (M.q_le j _ (hP _ h1)).trans (M.P_mass k j hj h _ h1)
  linarith

theorem abs_geo {k j : ℕ} (hj : 1 ≤ j) (h : j + k = J) (f : E) :
    Λ |geo (R.q j * R.P k j) f| ≤ 2 * Λ |f| :=
  (M.mono ((geo_pos ((R.q_pos j).mul (R.invariants k j hj h).1) (R.norm_qP hj h)).abs_apply_le
    f)).trans (M.geo_mass hj h (abs_nonneg f)).2

theorem abs_qs (j i : ℕ) (f : E) : Λ |R.q j (R.s i f)| ≤ 1/2 * Λ |f| := by
  have h1 : |R.q j (R.s i f)| ≤ R.q j (R.s i |f|) :=
    ((R.q_pos j).abs_apply_le _).trans ((R.q_pos j).mono ((R.s_pos i).abs_apply_le f))
  have h2 := R.s_pos i |f| (abs_nonneg f)
  exact (M.mono h1).trans ((M.q_le j _ h2).trans (M.s_le i _ (abs_nonneg f)))

theorem abs_W {k j : ℕ} (hj : 1 ≤ j) (h : j + k = J) (f : E) : Λ |R.W k j f| ≤ Λ |f| := by
  have h1 : R.W k j f = geo (R.q j * R.P k j) (R.q j (R.s j f)) := rfl
  rw [h1]
  linarith [M.abs_geo hj h (R.q j (R.s j f)), M.abs_qs j j f]

theorem abs_G {g : ℕ → E} (hg : ∀ i, i < J → g i = 0) : ∀ k j, 1 ≤ j → j + k = J →
    Λ |R.G g k j| ≤ 2 * Λ |g J|
  | 0, j, hj, h => by
    obtain rfl : j = J := by omega
    exact M.abs_geo hj h (g j)
  | k+1, j, hj, h => by
    have ih := abs_G hg k (j+1) (by omega) (by omega)
    have h1 : R.G g (k+1) j = geo (R.q j * R.P (k+1) j) (g j + R.q j
      (if R.sw j then - R.s (j+1) (R.G g k (j+1)) else R.s (j+1) (R.G g k (j+1)))) := rfl
    have h2 : |g j + R.q j (if R.sw j then - R.s (j+1) (R.G g k (j+1))
        else R.s (j+1) (R.G g k (j+1)))| = |R.q j (R.s (j+1) (R.G g k (j+1)))| := by
      rw [hg j (by omega), zero_add]
      split_ifs
      · rw [map_neg, abs_neg]
      · rfl
    rw [h1]
    refine (M.abs_geo hj h _).trans ?_
    rw [h2]
    linarith [M.abs_qs j (j+1) (R.G g k (j+1))]

/-- The mass of a solution is at most the mass of the input in the last row. -/
theorem solution {H g : ℕ → E} (hg : ∀ i, i < J → g i = 0) (h0 : H 0 = 0)
    (h : ∀ i, 1 ≤ i → i ≤ J → H i = g i + R.q i (R.cpl H i)) :
    ∀ i, i ≤ J → Λ |H i| ≤ i * (2 * Λ |g J|)
  | 0, _ => by simp [h0]
  | i+1, hi => by
    have ih := solution hg h0 h i (by omega)
    have h1 := R.reduce (J - (i+1)) (i+1) (by omega) (by omega) fun k hk => h k (by omega)
    rw [Nat.add_sub_cancel] at h1
    rw [h1]
    have h2 := M.mono (abs_add_le (R.W (J - (i+1)) (i+1) (H i)) (R.G g (J - (i+1)) (i+1)))
    rw [map_add] at h2
    have h3 := M.abs_W (k := J - (i+1)) (j := i+1) (by omega) (by omega) (H i)
    have h4 := M.abs_G hg (J - (i+1)) (i+1) (by omega) (by omega)
    push_cast
    linarith

end Mass
end Rows

namespace Plane

/-! ### The integral on L¹ ∩ C_b -/

/-- f ↦ ∫ f. -/
def intL : BInt →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f.fn x
      map_add' := fun f g => integral_add f.integrable g.integrable
      map_smul' := fun c f => integral_const_mul c _ } 1 fun f => by
    rw [one_mul]
    exact (abs_integral_le_integral_abs).trans f.integral_abs_le

theorem intL_apply (f : BInt) : intL f = ∫ x, f.fn x := rfl

theorem intL_abs (f : BInt) : intL |f| = ∫ x, |f.fn x| := rfl

theorem intL_cv {ν : Measure ℝ} [IsFiniteMeasure ν] {c : ℝ} (hν : ν.real univ ≤ c) {f : BInt}
    (hf : 0 ≤ f) : intL (cvE ν f) ≤ c * intL f := by
  have h1 : intL (cvE ν f) = ν.real univ * intL f := integral_mcv ν (map_continuous f.fn) f.integrable
  rw [h1]
  exact mul_le_mul_of_nonneg_right hν (integral_nonneg fun x => BInt.nonneg_iff.1 hf x)

theorem rows_mass {J : ℕ} (S : Sys J) {q : ℕ → ℝ →ᵇ ℝ} (hq : S.Fill q) (h1 : ∀ j x, q j x ≤ 1)
    (hP : S.P.real univ ≤ 1/2) : (S.rows repE hq).Mass intL where
  pos f hf := integral_nonneg fun x => BInt.nonneg_iff.1 hf x
  s_le j f hf := intL_cv (S.s_mass j) hf
  V_le j f hf := by
    have h2 := intL_cv (S.V_mass j) hf
    rw [one_mul] at h2
    exact h2
  q_le j f hf := by
    refine integral_mono (mulE (q j) f).integrable f.integrable fun x => ?_
    exact mul_le_of_le_one_left (BInt.nonneg_iff.1 hf x) (h1 j x)
  P_le f hf := intL_cv hP hf

variable {α : ℝ}

/-- An integrable solution of the homogeneous linear equation on an infinite table vanishes if
the masses vanish along the interchanges. -/
theorem Inf.lin_zero (hi : Inf α) (h0 : 0 < α) (h : α ≤ 1/2) {q : ℕ → ℝ →ᵇ ℝ}
    (hq0 : ∀ i x, 0 ≤ q i x) (hq1 : ∀ i x, q i x ≤ 1) {X : ℕ → BInt} (hX0 : X 0 = 0)
    (hX : ∀ i, 1 ≤ i → (X i).fn = q i * KB α ⊤ (fun k => (X k).fn) i)
    (hm : Tendsto (fun t => ∫ x, |(X (t+1)).fn x|) (swf α) (𝓝 0)) (j : ℕ) : X j = 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact hX0
  haveI := hi.swf_neBot h0 h
  have key : ∀ t, j ≤ t → ∫ x, |(X j).fn x| ≤ j * ∫ x, |(X (t+1)).fn x| := by
    intro t ht
    have hA := hi.adm h0 h (show 1 ≤ t by omega)
    have hd := hi t (by omega)
    have hq : (tableSys hA).Fill q := ⟨hq0, fun j _ => hq1 j, fun j x => (hq1 j x).trans (by norm_num)⟩
    have hP : (tableSys hA).P.real univ ≤ 1/2 := by
      refine le_trans ?_ ((tableSys hA).last_one hd.ne').1
      rw [measureReal_add_apply]
      exact le_add_of_nonneg_right measureReal_nonneg
    have M := rows_mass (tableSys hA) hq hq1 hP
    -- the input in the last row
    set e : BInt := mulE (q t) (cvE (sM (row α (t+1)).c) (X (t+1))) with he
    have hXe : ∀ i, 1 ≤ i → i ≤ t → X i = (if i = t then e else 0) +
        repE.mu (q i) ((tableSys hA).K repE X i) := by
      intro i h5 h6
      refine BInt.ext ?_
      have h7 : ((if i = t then e else 0) + repE.mu (q i) ((tableSys hA).K repE X i) : BInt).fn =
          (if i = t then e else 0 : BInt).fn + q i * ((tableSys hA).K repE X i).fn := rfl
      rw [h7, K_fn, hX i h5, KB_top hA (B := fun k => (X k).fn) (by rw [hX0]; rfl) h5 h6, mul_add,
        add_comm]
      congr 1
      by_cases h8 : i = t
      · subst h8; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
      · rw [ite_eq_right h8, ite_eq_right h8, mul_zero]; rfl
    have h9 := M.solution (g := fun i => (tableSys hA).sg i • if i = t then e else 0)
      (H := fun i => (tableSys hA).sg i • X i)
      (fun i hi => by rw [ite_eq_right hi.ne, smul_zero]) (by simp only [hX0, smul_zero])
      (fun i h5 h6 => ((tableSys hA).lin_iff repE hq (fun i => if i = t then e else 0) X h5 h6).1
        (hXe i h5 h6)) j ht
    have habs : ∀ i (f : BInt), intL |(tableSys hA).sg i • f| = ∫ x, |f.fn x| := fun i f => by
      rw [intL_abs]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change |(tableSys hA).sg i * f.fn x| = |f.fn x|
      rw [abs_mul, (tableSys hA).sg_abs, one_mul]
    simp only [habs, ite_true] at h9
    refine h9.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have h10 := M.abs_qs t (t+1) (X (t+1))
    have h11 : intL |(X (t+1))| = ∫ x, |(X (t+1)).fn x| := rfl
    have h12 : intL |((tableSys hA).rows repE hq).q t (((tableSys hA).rows repE hq).s (t+1)
      (X (t+1)))| = ∫ x, |e.fn x| := rfl
    rw [h11, h12] at h10
    linarith
  have h1 : ∫ x, |(X j).fn x| ≤ 0 := by
    have h2 := hm.const_mul (j:ℝ)
    rw [mul_zero] at h2
    exact ge_of_tendsto h2 ((swf_ge j).mono key)
  have h2 : (fun x => |(X j).fn x|) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) (X j).integrable.abs).1
      (le_antisymm h1 (integral_nonneg fun x => abs_nonneg _))
  have h3 : (fun x => |(X j).fn x|) = fun _ => 0 :=
    (Continuous.ae_eq_iff_eq volume (map_continuous (X j).fn).abs continuous_const).1 h2
  refine BInt.ext (BoundedContinuousFunction.ext fun x => ?_)
  exact abs_eq_zero.1 (congrFun h3 x)

/-- Two competitors on an infinite table with the same fillings agree. -/
theorem Competitor.unique_inf (hL : IsLen α ⊤) {T ρ T' ρ' : ℕ → ℝ → ℝ} {τ τ' : ℝ → ℝ}
    (C : Competitor α ⊤ T ρ τ) (C' : Competitor α ⊤ T' ρ' τ') {q : ℕ → ℝ →ᵇ ℝ}
    (hq0 : ∀ i x, 0 ≤ q i x) (hq1 : ∀ i x, q i x ≤ 1)
    (hH : ∀ i, 1 ≤ i → holes ⊤ T ρ τ i =ᵐ[volume] fun x => q i x * T i x)
    (hH' : ∀ i, 1 ≤ i → holes ⊤ T' ρ' τ' i =ᵐ[volume] fun x => q i x * T' i x) {j : ℕ}
    (hj : 1 ≤ j) : T j =ᵐ[volume] T' j := by
  have h0 := hL.pos
  have h := hL.le_half
  -- bounded continuous representatives
  have rep : ∀ {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}, Competitor α ⊤ T ρ τ →
      (∀ i, 1 ≤ i → holes ⊤ T ρ τ i =ᵐ[volume] fun x => q i x * T i x) →
      ∃ B : ℕ → ℝ →ᵇ ℝ, (∀ i, 1 ≤ i → T i =ᵐ[volume] B i) ∧ (∀ i, 1 ≤ i → ∀ x, B i x =
        (if i = 1 then sP α x else 0) + (row α i).σ * KB α ⊤ (sgB α q B) i x) := by
    intro T ρ τ C hH
    choose B hB using exists_B hL (fun j h1 h2 => LL.of_one (memLp_one_iff_integrable.2 (C.int_H h1 h2)))
    have hT : ∀ i, 1 ≤ i → T i =ᵐ[volume] B i := fun i h1 => by
      filter_upwards [C.eq i h1 le_top] with x hx
      rw [hx, hB i h1 le_top x]
    refine ⟨B, hT, fun i h1 x => ?_⟩
    have hHB : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ ⊤ → holes ⊤ T ρ τ j =ᵐ[volume] fun x => q j x * B j x :=
      fun j h1 _ => by filter_upwards [hH j h1, hT j h1] with x hx hy; rw [hx, hy]
    rw [hB i h1 le_top x, KPt_ae hHB h1 le_top x]
    unfold KPt
    rw [KP_congr (h := fun k y => (row α k).σ * (q k y * B k y)) (h' := fun k y => (sgB α q B k) y)
      (fun k h3 _ y => by rw [sgB_of α q B h3]; rfl) h1 le_top x, KP_KB hL h1 le_top]
  obtain ⟨B, hT, hB⟩ := rep C hH
  obtain ⟨B', hT', hB'⟩ := rep C' hH'
  -- the difference of the signed holes
  have hY : ∀ i, 1 ≤ i → Integrable (sgB α q B i - sgB α q B' i : ℝ →ᵇ ℝ) ∧
      ∫ x, |(sgB α q B i - sgB α q B' i : ℝ →ᵇ ℝ) x| ≤
        (∫ x, holes ⊤ T ρ τ i x) + ∫ x, holes ⊤ T' ρ' τ' i x := by
    intro i h1
    have e1 : (sgB α q B i - sgB α q B' i : ℝ →ᵇ ℝ) =ᵐ[volume]
        fun x => (row α i).σ * (holes ⊤ T ρ τ i x - holes ⊤ T' ρ' τ' i x) := by
      filter_upwards [hH i h1, hH' i h1, hT i h1, hT' i h1] with x a1 a2 a3 a4
      rw [a1, a2, a3, a4, sgB_of α q B h1, sgB_of α q B' h1]
      change (row α i).σ * (q i x * B i x) - (row α i).σ * (q i x * B' i x) = _
      ring
    have i1 := C.int_H h1 le_top
    have i2 := C'.int_H h1 le_top
    refine ⟨((i1.sub i2).const_mul _).congr e1.symm, ?_⟩
    rw [← integral_add i1 i2]
    refine integral_mono_ae (((i1.sub i2).const_mul _).congr e1.symm).abs (i1.add i2) ?_
    filter_upwards [e1, C.H_nonneg h1 le_top, C'.H_nonneg h1 le_top] with x a1 a2 a3
    change |(sgB α q B i - sgB α q B' i : ℝ →ᵇ ℝ) x| ≤ holes ⊤ T ρ τ i x + holes ⊤ T' ρ' τ' i x
    have hs : |(row α i).σ| = 1 := by rcases sg_cases α i with h | h <;> rw [h] <;> norm_num
    change |(sgB α q B i - sgB α q B' i : ℝ →ᵇ ℝ) x| ≤ _
    rw [a1, abs_mul, hs, one_mul]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  let X : ℕ → BInt := fun i => if h1 : 1 ≤ i then BInt.mk _ (hY i h1).1 else 0
  have hXfn : ∀ i, (X i).fn = sgB α q B i - sgB α q B' i := fun i => by
    by_cases h1 : 1 ≤ i
    · change (if h1 : 1 ≤ i then BInt.mk _ (hY i h1).1 else 0).fn = _
      rw [dite_eq_left h1]; rfl
    · change (if h1 : 1 ≤ i then BInt.mk _ (hY i h1).1 else 0).fn = _
      rw [dite_eq_right h1]
      obtain rfl : i = 0 := by omega
      rw [sgB_zero, sgB_zero, sub_zero]; rfl
  have hX0 : X 0 = 0 := dite_eq_right (by omega)
  have hBB : ∀ i, 1 ≤ i → ∀ x, B i x - B' i x =
      (row α i).σ * KB α ⊤ (fun k => sgB α q B k - sgB α q B' k) i x := fun i h1 x => by
    rw [hB i h1 x, hB' i h1 x, KB_sub, sub_apply]; ring
  have hXe : ∀ i, 1 ≤ i → (X i).fn = q i * KB α ⊤ (fun k => (X k).fn) i := by
    intro i h1
    simp only [hXfn]
    refine BoundedContinuousFunction.ext fun x => ?_
    rw [sgB_of α q B h1, sgB_of α q B' h1]
    change (row α i).σ * (q i x * B i x) - (row α i).σ * (q i x * B' i x) =
      q i x * KB α ⊤ (fun k => sgB α q B k - sgB α q B' k) i x
    have h3 := hBB i h1 x
    have hs := sg_sq α i
    linear_combination ((row α i).σ * q i x) * h3 +
      (q i x * KB α ⊤ (fun k => sgB α q B k - sgB α q B' k) i x) * hs
  have hm : Tendsto (fun t => ∫ x, |(X (t+1)).fn x|) (swf α) (𝓝 0) := by
    have h3 := (C.mass_tendsto hL).2.add (C'.mass_tendsto hL).2
    rw [add_zero] at h3
    refine squeeze_zero (fun t => integral_nonneg fun x => abs_nonneg _) (fun t => ?_) h3
    rw [hXfn]
    exact (hY (t+1) (by omega)).2
  have hz := hL.isInf.lin_zero h0 h hq0 hq1 hX0 hXe hm
  have hfin : ∀ x, B j x = B' j x := fun x => by
    have h3 := hBB j hj x
    have h4 : (fun k => sgB α q B k - sgB α q B' k) = fun k => (0 : ℝ →ᵇ ℝ) := funext fun k => by
      rw [← hXfn k, hz k]; rfl
    have h5 : KB α ⊤ (fun _ => (0 : ℝ →ᵇ ℝ)) j = 0 := by
      have := KB_sub (α := α) (N := ⊤) (fun _ => (0 : ℝ →ᵇ ℝ)) (fun _ => 0) j
      simpa using this
    rw [h4, h5] at h3
    have h6 : (0 : ℝ →ᵇ ℝ) x = 0 := rfl
    rw [h6, mul_zero] at h3
    linarith
  filter_upwards [hT j hj, hT' j hj] with x a1 a2
  rw [a1, a2, hfin x]

#print axioms Competitor.unique_inf
end Plane
end XXZ.AnnalsGibbs.TBA
end
