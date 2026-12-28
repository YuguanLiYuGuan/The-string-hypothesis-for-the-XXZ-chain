import AnnalsGibbs.ClaudeTBAPress

/-!
Continuity in the anisotropy of the derivatives of the pressure (08_easyplane.tex:451-454): "The pressure is continuous in
anisotropy by the operator norm bound on the change per bond.  Its derivatives p_z, p_b are continuous there as well by convexity
and differentiability in each variable, using two-sided difference quotients."

P(α,b,z) is convex in (b,z) and differentiable in each variable at all real b, z.  If L⁻¹log Z_L tends to P at the rational
angles, then |P(α,b,z) - P(α',b,z)| ≤ |b||cos πα - cos πα'|, and P, P_b, P_z are jointly continuous on 0 < α ≤ 1/2, b, z ∈ ℝ.
Rational limit angles are included.  With them ν, e and S_YY are continuous in the angle for z ≤ 0.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### Difference quotients -/

/-- Subgradients of functions F_n at x_n → x₀ converge to the derivative of the limit at x₀. -/
theorem tendsto_slope {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {F₀ : ℝ → ℝ} {x g : ι → ℝ} {x₀ g₀ : ℝ}
    (hF : ∀ δ : ℝ, Tendsto (fun n => F n (x n + δ)) l (𝓝 (F₀ (x₀ + δ))))
    (hg : ∀ᶠ n in l, ∀ y, F n (x n) + (y - x n) * g n ≤ F n y) (hd : HasDerivAt F₀ g₀ x₀) :
    Tendsto g l (𝓝 g₀) := by
  have h0 : Tendsto (fun n => F n (x n)) l (𝓝 (F₀ x₀)) := by simpa using hF 0
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 hd
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := (Metric.tendsto_nhds.1 hs (ε/2) (half_pos hε))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨r, hr, h2⟩ := h1
  have hp := h2 (y := r/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith) (half_pos hr).ne'
  have hm := h2 (y := -(r/2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)]; linarith)
    (neg_ne_zero.2 (half_pos hr).ne')
  have hδ : 0 < r/2 := half_pos hr
  generalize r/2 = δ at hp hm hδ
  have h3 : Tendsto (fun n => (F n (x n + δ) - F n (x n)) / δ) l (𝓝 ((F₀ (x₀ + δ) - F₀ x₀) / δ)) :=
    ((hF δ).sub h0).div_const δ
  have h4 : Tendsto (fun n => (F n (x n) - F n (x n + -δ)) / δ) l (𝓝 ((F₀ x₀ - F₀ (x₀ + -δ)) / δ)) :=
    (h0.sub (hF (-δ))).div_const δ
  rw [Real.dist_eq, smul_eq_mul, abs_lt] at hp hm
  have ep : δ⁻¹ * (F₀ (x₀ + δ) - F₀ x₀) = (F₀ (x₀ + δ) - F₀ x₀) / δ := by ring
  have em : (-δ)⁻¹ * (F₀ (x₀ + -δ) - F₀ x₀) = (F₀ x₀ - F₀ (x₀ + -δ)) / δ := by rw [inv_neg]; ring
  rw [ep] at hp
  rw [em] at hm
  filter_upwards [hg, Metric.tendsto_nhds.1 h3 (ε/2) (half_pos hε), Metric.tendsto_nhds.1 h4 (ε/2) (half_pos hε)] with n h5 h6 h7
  rw [Real.dist_eq, abs_lt] at h6 h7
  have h8 : g n ≤ (F n (x n + δ) - F n (x n)) / δ := by
    rw [le_div_iff₀ hδ]
    have := h5 (x n + δ)
    rw [add_sub_cancel_left] at this
    linarith
  have h9 : (F n (x n) - F n (x n + -δ)) / δ ≤ g n := by
    rw [div_le_iff₀ hδ]
    have := h5 (x n + -δ)
    rw [add_sub_cancel_left] at this
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hp.1, hp.2, hm.1, hm.2, h6.1, h6.2, h7.1, h7.2]

/-! ### Evenness in the field -/

variable {α : ℝ} {N : ℕ∞}

/-- T_j and H_j of an infinite table are even in z. -/
theorem tot_hole_neg (hL : IsLen α ⊤) (b z : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    tot α b (-z) j = tot α b z j ∧ hole α b (-z) j = hole α b z j := by
  have hN := hL.eq_len
  have h1 : TE α b (-z) j =ᵐ[volume] TE α b z j := by
    refine (eqComp hL b (-z)).densities hL b z (fun i h2 _ => Eventually.of_forall fun x => ⟨?_, fun h3 => ?_⟩) hj le_top
    · have h4 : thE ⊤ α b (-z) i x = thE ⊤ α b z i x := by
        have h5 : ¬ (i:ℕ∞) = ⊤ := ENat.natCast_ne_top i
        unfold thE
        rw [ite_eq_right h5, ite_eq_right h5, lE_neg hL b z h2 le_top x]
      unfold rhoE TE
      rw [h4]
    · exact absurd h3 (ENat.natCast_ne_top i)
  have h2 : (tot α b (-z) j).fn = (tot α b z j).fn := by
    have := (Continuous.ae_eq_iff_eq volume (map_continuous (tot α b (-z) j).fn) (map_continuous (tot α b z j).fn)).1 h1
    exact DFunLike.coe_injective this
  have h3 : tot α b (-z) j = tot α b z j := BInt.ext h2
  refine ⟨h3, BInt.ext (BoundedContinuousFunction.ext fun x => ?_)⟩
  have hd := (hL.d_pos j hj (lt_top_iff_ne_top.2 (ENat.natCast_ne_top j))).ne'
  have e1 := (planeSol hL.pos hL.le_half b (-z)).hole j hj (hN ▸ le_top) x
  have e2 := (planeSol hL.pos hL.le_half b z).hole j hj (hN ▸ le_top) x
  have e3 : qP α (-z) j (lE α b (-z) j x) = qP α z j (lE α b z j x) := by
    rw [lE_neg hL b z hj le_top x]
    unfold qP
    rw [ite_eq_right hd, ite_eq_right hd]
  have e4 : (hole α b (-z) j).fn x = qP α (-z) j (lE α b (-z) j x) * (tot α b (-z) j).fn x := e1
  have e5 : (hole α b z j).fn x = qP α z j (lE α b z j x) * (tot α b z j).fn x := e2
  rw [e4, e5, e3, h3]

/-- e is even in z on an infinite table. -/
theorem enE_neg (hL : IsLen α ⊤) (b z : ℝ) : enE ⊤ α b (-z) = enE ⊤ α b z := by
  rw [enE_eq hL, enE_eq hL, (tot_hole_neg hL b z le_rfl).2]

/-! ### The derivatives at every real field -/

/-- P_z: ν - 1/2 for z ≤ 0 and 1/2 - ν(b,-z) for z > 0. -/
def Pz (α b z : ℝ) : ℝ := if z ≤ 0 then nuE (len α) α b z - 1/2 else 1/2 - nuE (len α) α b (-z)

/-- e = -P_b at every real b and z, for every table. -/
theorem hasDerivAt_Pr_b_all (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) :
    HasDerivAt (fun b => Pr α b z) (-enE (len α) α b z) b := by
  have hL := isLen_len h0 h
  rcases le_or_gt z 0 with hz | hz
  · exact hasDerivAt_Pr_b hL b z fun _ => hz
  · by_cases hN : len α = ⊤
    · have h1 := hasDerivAt_Pr_b hL b (-z) fun _ => by linarith
      have h2 : (fun b => Pr α b (-z)) = fun b => Pr α b z := funext fun b => Pr_neg hL b z
      rw [h2] at h1
      rw [hN] at h1 hL ⊢
      rwa [enE_neg hL] at h1
    · exact hasDerivAt_Pr_b hL b z fun e => absurd e hN

/-- P_z exists at every real b and z, for every table. -/
theorem hasDerivAt_Pr_z_all (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) :
    HasDerivAt (fun z => Pr α b z) (Pz α b z) z := by
  have hL := isLen_len h0 h
  have key : ∀ z : ℝ, z ≤ 0 → HasDerivAt (fun z => Pr α b z) (nuE (len α) α b z - 1/2) z := fun z hz =>
    (variational hL b fun _ => hz).deriv_z
  unfold Pz
  split_ifs with hz
  · exact key z hz
  · have h1 := (key (-z) (by linarith [not_le.1 hz])).comp z (hasDerivAt_neg z)
    have h2 : (fun z => Pr α b z) ∘ Neg.neg = fun z => Pr α b z := funext fun z => Pr_neg hL b z
    rw [h2] at h1
    exact h1.congr_deriv (by ring)

/-- The tangent plane of P at (b,z) lies below P, for every real z. -/
theorem Pr_tangent (h0 : 0 < α) (h : α ≤ 1/2) (b z b' z' : ℝ) :
    Pr α b z + (b' - b) * -enE (len α) α b z + (z' - z) * Pz α b z ≤ Pr α b' z' := by
  have hL := isLen_len h0 h
  unfold Pz
  split_ifs with hz
  · have := Pr_subgradient hL b z b' z' fun _ => hz
    linarith
  · have h1 := Pr_subgradient hL b (-z) b' (-z') fun _ => by linarith [not_le.1 hz]
    rw [Pr_neg hL, Pr_neg hL] at h1
    have h2 : enE (len α) α b (-z) = enE (len α) α b z := by
      have h3 := (hasDerivAt_Pr_b hL b (-z) fun _ => by linarith [not_le.1 hz])
      have h4 : (fun b => Pr α b (-z)) = fun b => Pr α b z := funext fun b => Pr_neg hL b z
      rw [h4] at h3
      have h5 := h3.unique (hasDerivAt_Pr_b_all h0 h b z)
      linarith
    rw [h2] at h1
    linarith

/-- |P_z| ≤ 1/2. -/
theorem abs_Pz (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) : |Pz α b z| ≤ 1/2 := by
  have hL := isLen_len h0 h
  unfold Pz
  split_ifs with hz
  · rw [abs_le]
    constructor <;> linarith [nuE_nonneg hL b z, nuE_le hL b hz]
  · have hz' : -z ≤ 0 := by linarith [not_le.1 hz]
    rw [abs_le]
    constructor <;> linarith [nuE_nonneg hL b (-z), nuE_le hL b hz']

/-- Two values of a function with tangent planes at both points. -/
theorem tangent_two {P P₀ x y e e₀ q q₀ : ℝ} (h1 : P₀ + x * -e₀ + y * q₀ ≤ P) (h2 : P + -x * -e + -y * q ≤ P₀)
    (hq : |q| ≤ 1/2) (hq₀ : |q₀| ≤ 1/2) : ‖P - P₀‖ ≤ |x| * (|e| + |e₀|) + |y| * (1/2) := by
  have c1 : |x * e₀| = |x| * |e₀| := abs_mul _ _
  have c2 : |x * e| = |x| * |e| := abs_mul _ _
  have c3 : |y * q₀| ≤ |y| * (1/2) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq₀ (abs_nonneg _)
  have c4 : |y * q| ≤ |y| * (1/2) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have d1 := neg_abs_le (x * e₀)
  have d2 := le_abs_self (x * e₀)
  have d3 := neg_abs_le (x * e)
  have d4 := le_abs_self (x * e)
  have d5 := neg_abs_le (y * q₀)
  have d6 := le_abs_self (y * q)
  have e1 : 0 ≤ |x| * |e₀| := by positivity
  have e2 : 0 ≤ |x| * |e| := by positivity
  rw [Real.norm_eq_abs, abs_le, mul_add]
  constructor <;> linarith

/-- P is continuous in (b,z) for every table. -/
theorem continuous_Pr (h0 : 0 < α) (h : α ≤ 1/2) : Continuous fun p : ℝ × ℝ => Pr α p.1 p.2 := by
  have hL := isLen_len h0 h
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  have hc := (continuous_enE hL).tendsto p₀
  have h1 : Tendsto (fun p : ℝ × ℝ => p.1 - p₀.1) (𝓝 p₀) (𝓝 0) := by
    have : Continuous fun p : ℝ × ℝ => p.1 - p₀.1 := by fun_prop
    simpa using this.tendsto p₀
  have h2 : Tendsto (fun p : ℝ × ℝ => p.2 - p₀.2) (𝓝 p₀) (𝓝 0) := by
    have : Continuous fun p : ℝ × ℝ => p.2 - p₀.2 := by fun_prop
    simpa using this.tendsto p₀
  have h3 : Tendsto (fun p : ℝ × ℝ => |p.1 - p₀.1| * (|enE (len α) α p.1 p.2| + |enE (len α) α p₀.1 p₀.2|) +
      |p.2 - p₀.2| * (1/2)) (𝓝 p₀) (𝓝 0) := by
    have := (h1.abs.mul (hc.abs.add_const |enE (len α) α p₀.1 p₀.2|)).add (h2.abs.mul_const (1/2))
    simpa using this
  have h4 : Tendsto (fun p : ℝ × ℝ => Pr α p.1 p.2 - Pr α p₀.1 p₀.2) (𝓝 p₀) (𝓝 0) := by
    refine squeeze_zero_norm (fun p => ?_) h3
    refine tangent_two (Pr_tangent h0 h p₀.1 p₀.2 p.1 p.2) ?_ (abs_Pz h0 h p.1 p.2) (abs_Pz h0 h p₀.1 p₀.2)
    have h5 := Pr_tangent h0 h p.1 p.2 p₀.1 p₀.2
    rwa [← neg_sub p.1 p₀.1, ← neg_sub p.2 p₀.2] at h5
  have h5 := h4.add_const (Pr α p₀.1 p₀.2)
  simp only [sub_add_cancel, zero_add] at h5
  exact h5

/-! ### Continuity in the anisotropy -/

/-- P is Lipschitz in Δ = cos πα with the constant |b|. -/
def LipAngle : Prop := ∀ α α' b z : ℝ, 0 < α → α ≤ 1/2 → 0 < α' → α' ≤ 1/2 →
  |Pr α b z - Pr α' b z| ≤ |b| * |Real.cos (π * α) - Real.cos (π * α')|

section Limit
variable {ι : Type*} {l : Filter ι} {a b z : ι → ℝ} {b₀ z₀ : ℝ} (hA : LipAngle) (h0 : 0 < α) (h : α ≤ 1/2)
  (ha0 : ∀ᶠ n in l, 0 < a n ∧ a n ≤ 1/2) (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 b₀)) (hz : Tendsto z l (𝓝 z₀))
include hA h0 h ha0 ha hb hz

/-- P is continuous in (α,b,z), at rational angles as well. -/
theorem tendsto_Pr_angle : Tendsto (fun n => Pr (a n) (b n) (z n)) l (𝓝 (Pr α b₀ z₀)) := by
  have hc : Tendsto (fun p : ℝ × ℝ => Pr α p.1 p.2) (𝓝 (b₀, z₀)) (𝓝 (Pr α b₀ z₀)) := (continuous_Pr h0 h).tendsto (b₀, z₀)
  have h1 : Tendsto (fun n => Pr α (b n) (z n)) l (𝓝 (Pr α b₀ z₀)) :=
    Tendsto.comp (g := fun p : ℝ × ℝ => Pr α p.1 p.2) (f := fun n => (b n, z n)) hc (hb.prodMk_nhds hz)
  have h2 : Tendsto (fun n => |b n| * |Real.cos (π * a n) - Real.cos (π * α)|) l (𝓝 0) := by
    have hc : Continuous fun x : ℝ => |Real.cos (π * x) - Real.cos (π * α)| := by fun_prop
    have h3 := (hc.tendsto α).comp ha
    rw [sub_self, abs_zero] at h3
    simpa using hb.abs.mul h3
  have h4 : Tendsto (fun n => Pr (a n) (b n) (z n) - Pr α (b n) (z n)) l (𝓝 0) :=
    squeeze_zero_norm' (ha0.mono fun n hn => hA (a n) α (b n) (z n) hn.1 hn.2 h0 h) h2
  have h5 := h4.add h1
  simp only [sub_add_cancel, zero_add] at h5
  exact h5

/-- P_z is continuous in (α,b,z), at rational angles as well. -/
theorem tendsto_Pz : Tendsto (fun n => Pz (a n) (b n) (z n)) l (𝓝 (Pz α b₀ z₀)) := by
  refine tendsto_slope (F := fun n y => Pr (a n) (b n) y) (F₀ := fun y => Pr α b₀ y) (x := z)
    (fun δ => tendsto_Pr_angle hA h0 h ha0 ha hb (hz.add_const δ)) ?_ (hasDerivAt_Pr_z_all h0 h b₀ z₀)
  filter_upwards [ha0] with n hn y
  have := Pr_tangent hn.1 hn.2 (b n) (z n) (b n) y
  rwa [sub_self, zero_mul, add_zero] at this

/-- P_b = -e is continuous in (α,b,z), at rational angles as well. -/
theorem tendsto_enE_angle : Tendsto (fun n => enE (len (a n)) (a n) (b n) (z n)) l (𝓝 (enE (len α) α b₀ z₀)) := by
  have h1 : Tendsto (fun n => -enE (len (a n)) (a n) (b n) (z n)) l (𝓝 (-enE (len α) α b₀ z₀)) := by
    refine tendsto_slope (F := fun n y => Pr (a n) y (z n)) (F₀ := fun y => Pr α y z₀) (x := b)
      (fun δ => tendsto_Pr_angle hA h0 h ha0 ha (hb.add_const δ) hz) ?_ (hasDerivAt_Pr_b_all h0 h b₀ z₀)
    filter_upwards [ha0] with n hn y
    have := Pr_tangent hn.1 hn.2 (b n) (z n) y (z n)
    rwa [sub_self, zero_mul, add_zero] at this
  simpa using h1.neg

/-- ν and S_YY are continuous in (α,b,z) on z ≤ 0, at rational angles as well. -/
theorem tendsto_nuE_angle (hz' : ∀ᶠ n in l, z n ≤ 0) [l.NeBot] :
    Tendsto (fun n => nuE (len (a n)) (a n) (b n) (z n)) l (𝓝 (nuE (len α) α b₀ z₀)) ∧
      Tendsto (fun n => entE (len (a n)) (a n) (b n) (z n)) l (𝓝 (entE (len α) α b₀ z₀)) := by
  have hz0 : z₀ ≤ 0 := le_of_tendsto hz hz'
  have h1 : Tendsto (fun n => nuE (len (a n)) (a n) (b n) (z n)) l (𝓝 (nuE (len α) α b₀ z₀)) := by
    have h2 := (tendsto_Pz hA h0 h ha0 ha hb hz).add_const (1/2)
    have e : Pz α b₀ z₀ + 1/2 = nuE (len α) α b₀ z₀ := by unfold Pz; rw [ite_eq_left hz0]; ring
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [hz'] with n hn
    unfold Pz; rw [ite_eq_left hn]; ring
  refine ⟨h1, ?_⟩
  have h2 := ((tendsto_Pr_angle hA h0 h ha0 ha hb hz).add (hb.mul (tendsto_enE_angle hA h0 h ha0 ha hb hz))).sub
    (hz.mul (h1.sub_const (1/2)))
  have e := Pr_eq_equilibrium (isLen_len h0 h) b₀ z₀ fun _ => hz0
  have e' : Pr α b₀ z₀ + b₀ * enE (len α) α b₀ z₀ - z₀ * (nuE (len α) α b₀ z₀ - 1/2) = entE (len α) α b₀ z₀ := by linarith
  rw [e'] at h2
  refine h2.congr' ?_
  filter_upwards [ha0, hz'] with n hn hn'
  have := Pr_eq_equilibrium (isLen_len hn.1 hn.2) (b n) (z n) fun _ => hn'
  linarith

end Limit

/-- P, P_b and P_z are jointly continuous in (α,b,z) on 0 < α ≤ 1/2, b, z ∈ ℝ. -/
theorem continuousOn_derivatives (hA : LipAngle) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => Pr p.1 p.2.1 p.2.2) {p | 0 < p.1 ∧ p.1 ≤ 1/2} ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ => deriv (fun b => Pr p.1 b p.2.2) p.2.1) {p | 0 < p.1 ∧ p.1 ≤ 1/2} ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ => deriv (fun z => Pr p.1 p.2.1 z) p.2.2) {p | 0 < p.1 ∧ p.1 ≤ 1/2} := by
  have t1 : ∀ p₀ : ℝ × ℝ × ℝ, Tendsto (fun p : ℝ × ℝ × ℝ => p.1) (𝓝[{p | 0 < p.1 ∧ p.1 ≤ 1/2}] p₀) (𝓝 p₀.1) := fun p₀ =>
    (continuous_fst.tendsto p₀).mono_left nhdsWithin_le_nhds
  have t2 : ∀ p₀ : ℝ × ℝ × ℝ, Tendsto (fun p : ℝ × ℝ × ℝ => p.2.1) (𝓝[{p | 0 < p.1 ∧ p.1 ≤ 1/2}] p₀) (𝓝 p₀.2.1) := fun p₀ =>
    ((continuous_fst.comp continuous_snd).tendsto p₀).mono_left nhdsWithin_le_nhds
  have t3 : ∀ p₀ : ℝ × ℝ × ℝ, Tendsto (fun p : ℝ × ℝ × ℝ => p.2.2) (𝓝[{p | 0 < p.1 ∧ p.1 ≤ 1/2}] p₀) (𝓝 p₀.2.2) := fun p₀ =>
    ((continuous_snd.comp continuous_snd).tendsto p₀).mono_left nhdsWithin_le_nhds
  have t0 : ∀ p₀ : ℝ × ℝ × ℝ, ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝[{p | 0 < p.1 ∧ p.1 ≤ 1/2}] p₀, 0 < p.1 ∧ p.1 ≤ 1/2 := fun p₀ =>
    self_mem_nhdsWithin
  refine ⟨fun p₀ hp => tendsto_Pr_angle hA hp.1 hp.2 (t0 p₀) (t1 p₀) (t2 p₀) (t3 p₀), fun p₀ hp => ?_, fun p₀ hp => ?_⟩
  · have h1 := (tendsto_enE_angle hA hp.1 hp.2 (t0 p₀) (t1 p₀) (t2 p₀) (t3 p₀)).neg
    change Tendsto _ _ (𝓝 (deriv (fun b => Pr p₀.1 b p₀.2.2) p₀.2.1))
    rw [(hasDerivAt_Pr_b_all hp.1 hp.2 p₀.2.1 p₀.2.2).deriv]
    refine h1.congr' ?_
    filter_upwards [t0 p₀] with p hq
    rw [(hasDerivAt_Pr_b_all hq.1 hq.2 p.2.1 p.2.2).deriv]
  · have h1 := tendsto_Pz hA hp.1 hp.2 (t0 p₀) (t1 p₀) (t2 p₀) (t3 p₀)
    change Tendsto _ _ (𝓝 (deriv (fun z => Pr p₀.1 p₀.2.1 z) p₀.2.2))
    rw [(hasDerivAt_Pr_z_all hp.1 hp.2 p₀.2.1 p₀.2.2).deriv]
    refine h1.congr' ?_
    filter_upwards [t0 p₀] with p hq
    rw [(hasDerivAt_Pr_z_all hq.1 hq.2 p.2.1 p.2.2).deriv]

end XXZ.AnnalsGibbs.TBA.Plane

namespace XXZ.AnnalsGibbs.TBA.Chain

variable {J : ℝ} (hJ : J ≠ 0) (h hL hR φ : ℝ) (per : Bool)

include hJ in
/-- If L⁻¹ log Z_L → P at every rational angle, then P is Lipschitz in Δ with the constant |b|. -/
theorem Pr_lip (hr : ∀ α : ℝ, 0 < α → α ≤ 1/2 → ¬ Irrational α → ∀ b z,
      Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z))) :
    Plane.LipAngle := fun _ _ b z h0 h1 h0' h1' =>
  pressure_lip hJ h hL hR φ per (pressure_all hJ h hL hR φ per (fun a h2 h3 h4 => hr a h2 h3 h4 b z) h0 h1)
    (pressure_all hJ h hL hR φ per (fun a h2 h3 h4 => hr a h2 h3 h4 b z) h0' h1')

include hJ in
/-- The pressure p = lim L⁻¹ log Z_L and its derivatives p_b, p_z are jointly continuous in (α,b,z) on 0 < α ≤ 1/2, if p = P
at the rational angles. -/
theorem pressure_derivatives (hr : ∀ α : ℝ, 0 < α → α ≤ 1/2 → ¬ Irrational α → ∀ b z,
      Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z))) {p : ℝ → ℝ → ℝ → ℝ}
    (hp : ∀ α b z, 0 < α → α ≤ 1/2 → Tendsto (freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (p α b z))) :
    (∀ α b z, 0 < α → α ≤ 1/2 → DifferentiableAt ℝ (fun b => p α b z) b ∧ DifferentiableAt ℝ (fun z => p α b z) z) ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ => p q.1 q.2.1 q.2.2) {q | 0 < q.1 ∧ q.1 ≤ 1/2} ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ => deriv (fun b => p q.1 b q.2.2) q.2.1) {q | 0 < q.1 ∧ q.1 ≤ 1/2} ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ => deriv (fun z => p q.1 q.2.1 z) q.2.2) {q | 0 < q.1 ∧ q.1 ≤ 1/2} := by
  have e : ∀ α b z, 0 < α → α ≤ 1/2 → p α b z = Plane.Pr α b z := fun α b z h0 h1 =>
    tendsto_nhds_unique (hp α b z h0 h1) (pressure_all hJ h hL hR φ per (fun a h2 h3 h4 => hr a h2 h3 h4 b z) h0 h1)
  obtain ⟨h1, h2, h3⟩ := Plane.continuousOn_derivatives (Pr_lip hJ h hL hR φ per hr)
  refine ⟨fun α b z h0 h4 => ?_, h1.congr fun q hq => e _ _ _ hq.1 hq.2, h2.congr fun q hq => ?_, h3.congr fun q hq => ?_⟩
  · rw [show (fun b => p α b z) = fun b => Plane.Pr α b z from funext fun b => e α b z h0 h4,
      show (fun z => p α b z) = fun z => Plane.Pr α b z from funext fun z => e α b z h0 h4]
    exact ⟨(Plane.hasDerivAt_Pr_b_all h0 h4 b z).differentiableAt, (Plane.hasDerivAt_Pr_z_all h0 h4 b z).differentiableAt⟩
  · rw [show (fun b => p q.1 b q.2.2) = fun b => Plane.Pr q.1 b q.2.2 from funext fun b => e _ b _ hq.1 hq.2]
  · rw [show (fun z => p q.1 q.2.1 z) = fun z => Plane.Pr q.1 q.2.1 z from funext fun z => e _ _ z hq.1 hq.2]

#print axioms Plane.tendsto_Pz
#print axioms Plane.tendsto_enE_angle
#print axioms Plane.tendsto_nuE_angle
#print axioms Plane.continuousOn_derivatives
#print axioms pressure_derivatives
end XXZ.AnnalsGibbs.TBA.Chain
end
