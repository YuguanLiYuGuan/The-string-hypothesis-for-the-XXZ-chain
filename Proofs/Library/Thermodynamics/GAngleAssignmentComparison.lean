import XXZ.PhaseFourGAngleAssignmentPhase

/-! Step 70, step70_assignment.md §5. Compare two nearby centers
numbered by the same phase. The product of their scaled distance
and the derivative at an intermediate point is an integer. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles.Booking

def Numbered (f : ℝ → ℝ) (n x : ℝ) : Prop :=
  ∃ k : ℤ, n*f x = k + (1:ℝ)/2

def OnInterval (f : ℝ → ℝ) (l M C : ℝ) : Prop :=
  ∀ x ∈ Icc l M, 0 < deriv f x ∧ deriv f x ≤ C

variable {f : ℝ → ℝ} {l M C n x y H : ℝ}

theorem OnInterval.mvt (h : OnInterval f l M C) (hx : x ∈ Icc l M) (hy : y ∈ Icc l M) :
    ∃ z ∈ uIcc x y, f y - f x = (y-x)*deriv f z := by
  have m {a b : ℝ} (ha : a ∈ Icc l M) (hb : b ∈ Icc l M) (hab : a < b) :
      ∃ z ∈ Icc a b, f b-f a = (b-a)*deriv f z := by
    have hd : DifferentiableOn ℝ f (Icc a b) := by
      intro z hz
      have hz' := Icc_subset_Icc ha.1 hb.2 hz
      exact (differentiableAt_of_deriv_ne_zero (h z hz').1.ne').differentiableWithinAt
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f hab hd.continuousOn
      (hd.mono Ioo_subset_Icc_self)
    refine ⟨z,Ioo_subset_Icc_self hz,?_⟩
    rw [he,mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · rw [uIcc_of_le hxy.le]
    exact m hx hy hxy
  · subst y
    exact ⟨x,left_mem_uIcc,by ring⟩
  · obtain ⟨z,hz,he⟩ := m hy hx hxy
    rw [uIcc_comm,uIcc_of_le hxy.le]
    exact ⟨z,hz,by linarith⟩

theorem OnInterval.increment (h : OnInterval f l M C) (hn : 0 < n)
    (hx : x ∈ Icc l M) (hy : y ∈ Icc l M) (hX : Numbered f n x) (hY : Numbered f n y)
    (hs : n*|y-x| ≤ H) :
    ∃ (z : ℝ) (d : ℤ), z ∈ Icc l M ∧ dist x z ≤ dist x y ∧
      (d:ℝ) = n*(y-x)*deriv f z ∧ (x ≠ y → d ≠ 0) ∧ |(d:ℝ)| ≤ H*C := by
  obtain ⟨z,hz,he⟩ := h.mvt hx hy
  obtain ⟨k,hk⟩ := hX
  obtain ⟨m,hm⟩ := hY
  have hz' := uIcc_subset_Icc hx hy hz
  obtain ⟨hp,hu⟩ := h z hz'
  have hd : ((m-k:ℤ):ℝ) = n*(y-x)*deriv f z := by
    rw [Int.cast_sub,mul_assoc,← he,mul_sub,hm,hk]
    ring
  refine ⟨z,m-k,hz',dist_left_le_of_mem_uIcc hz,hd,?_,?_⟩
  · intro hne
    have hh : ((m-k:ℤ):ℝ) ≠ 0 := by
      rw [hd]
      exact mul_ne_zero (mul_ne_zero hn.ne' (sub_ne_zero.mpr hne.symm)) hp.ne'
    exact Int.cast_ne_zero.mp hh
  · rw [hd,abs_mul,abs_mul,abs_of_pos hn,abs_of_pos hp]
    exact mul_le_mul hs hu hp.le ((mul_nonneg hn.le (abs_nonneg _)).trans hs)

theorem onInterval_eventually {F : ℕ → ℝ → ℝ} {P : ℝ → ℝ}
    (h : TendstoUniformlyOn (fun n => deriv (F n)) P atTop (Icc l M)) (hc : Continuous P)
    (H : ℝ) {ε : ℝ} (he : 0 < ε) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc l M, ∀ z ∈ Icc l M,
      (m n:ℝ)*dist x z ≤ H → |P x - deriv (F n) z| < ε := by
  have hd : 0 < ε/2 := half_pos he
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn) (ε/2) hd
  have ht : Tendsto (fun i => H/(m i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ hd,ht.eventually_lt_const hδ,
    hm.eventually (eventually_gt_atTop 0)] with i h1 h2 h3 x hx z hz h4
  have h5 : dist x z ≤ H/(m i:ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr h3)).mpr
    (by rw [mul_comm]; exact h4)
  have h6 := hu x hx z hz (h5.trans_lt h2)
  rw [← Real.dist_eq]
  exact (dist_triangle _ (P z) _).trans_lt (by linarith [h1 z hz])

end XXZ.Step70.Angles.Booking

end

/-! Step 70, step70_assignment.md §5. A pair of nearby hits imposes
an approximate linear relation with bounded integer coefficients on
the two limiting phase derivatives. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles.Booking

def Near (f g : ℝ → ℝ) (l M n δ x : ℝ) : Prop :=
  x ∈ Icc l M ∧ Numbered f n x ∧
    ∃ y ∈ Icc l M, Numbered g n y ∧ n*dist x y ≤ δ

def labels (B : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(B:ℤ)) B) ×ˢ (Finset.Icc (-(B:ℤ)) B)).filter fun p => p.1 ≠ 0

theorem labels_mem {B : ℕ} {d e : ℤ} (hd : d ≠ 0) (h1 : |(d:ℝ)| ≤ B)
    (h2 : |(e:ℝ)| ≤ B) : (d,e) ∈ labels B := by
  have hu : |d| ≤ (B:ℤ) := by exact_mod_cast h1
  have hv : |e| ≤ (B:ℤ) := by exact_mod_cast h2
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (abs_le.mp hu),Finset.mem_Icc.mpr (abs_le.mp hv)⟩,hd⟩

private theorem comparison {δ d e X Y a b P Q C B : ℝ}
    (hX : d = X*a) (hY : e = Y*b)
    (hδ : 0 ≤ δ) (hd : |d| ≤ B) (he : |e| ≤ B)
    (ha : |a| ≤ C) (hb : |b| ≤ C)
    (hp : |P-a| ≤ δ) (hq : |Q-b| ≤ δ) (hxy : |X-Y| ≤ 2*δ) :
    |d*Q - e*P| ≤ (2*B + 2*C^2)*δ := by
  have hu : 0 ≤ C := (abs_nonneg _).trans ha
  have hv : 0 ≤ B := (abs_nonneg _).trans hd
  have hh : d*Q-e*P = d*(Q-b) + (-e)*(P-a) + (X-Y)*a*b := by rw [hX,hY]; ring
  rw [hh]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,abs_neg]
  have v1 := mul_le_mul hd hq (abs_nonneg _) hv
  have v2 := mul_le_mul he hp (abs_nonneg _) hv
  have v3 := mul_le_mul (mul_le_mul hxy ha (abs_nonneg _) (by positivity)) hb
    (abs_nonneg _) (by positivity)
  linarith

theorem close_pair {l M H n δ C x y P Q : ℝ} {f g : ℝ → ℝ} {B : ℕ}
    (hn : 0 < n) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hB : (H+2)*C ≤ (B:ℝ))
    (hf : OnInterval f l M C) (hg : OnInterval g l M C)
    (hx : Near f g l M n δ x) (hy : Near f g l M n δ y) (hne : x ≠ y)
    (hxy : n*dist x y ≤ H)
    (hp : ∀ z ∈ Icc l M, n*dist x z ≤ H+3 → |P - deriv f z| < δ)
    (hq : ∀ z ∈ Icc l M, n*dist x z ≤ H+3 → |Q - deriv g z| < δ) :
    ∃ p ∈ labels B, |(p.1:ℝ)*Q - (p.2:ℝ)*P| ≤ (2*B + 2*C^2)*δ := by
  obtain ⟨h1,h2,u,hu,hU,hx'⟩ := hx
  obtain ⟨h3,h4,v,hv,hV,hy'⟩ := hy
  have huv : n*dist u v ≤ H+2 := by
    have ht := mul_le_mul_of_nonneg_left (dist_triangle4 u x y v) hn.le
    rw [dist_comm u x] at ht
    linarith
  have hA : n*|y-x| ≤ H+2 := by rw [← Real.dist_eq,dist_comm]; linarith
  have hD : n*|v-u| ≤ H+2 := by rw [← Real.dist_eq,dist_comm]; exact huv
  obtain ⟨z,d,hz,hZ,hd,hd',hdB⟩ := hf.increment hn h1 h3 h2 h4 hA
  obtain ⟨w,e,hw,hW,he,_,heB⟩ := hg.increment hn hu hv hU hV hD
  have hdb := hdB.trans hB
  have heb := heB.trans hB
  refine ⟨(d,e),labels_mem (hd' hne) hdb heb,?_⟩
  have h5 : n*dist x z ≤ H+3 := by linarith [mul_le_mul_of_nonneg_left hZ hn.le]
  have h6 : n*dist x w ≤ H+3 := by
    linarith [mul_le_mul_of_nonneg_left hW hn.le,
      mul_le_mul_of_nonneg_left (dist_triangle x u w) hn.le]
  have hdiff : |n*(y-x)-n*(v-u)| ≤ 2*δ := by
    rw [Real.dist_eq,← abs_of_pos hn,← abs_mul] at hx' hy'
    obtain ⟨ha,hb⟩ := abs_le.mp hx'
    obtain ⟨ha',hb'⟩ := abs_le.mp hy'
    rw [abs_le]
    constructor <;> linarith
  exact comparison hd he hδ hdb heb (by rw [abs_of_pos (hf z hz).1]; exact (hf z hz).2)
    (by rw [abs_of_pos (hg w hw).1]; exact (hg w hw).2) (hp z hz h5).le
    (hq w hw h6).le hdiff

end XXZ.Step70.Angles.Booking

end

/-! Step 70, step70_assignment.md §5. Away from a finite set of
possible integer ratios, two hits cannot occur within H/n of one
another. Only uniform convergence of the derivatives is used. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles.Booking
open Contour.Extension

theorem finite_close_set {α l M : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    {j k : ℕ} (hne : j ≠ k) (hl : 0 < l) (hM : l ≤ M)
    {F G : ℕ → ℝ → ℝ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hf : TendstoUniformlyOn (fun n => deriv (F n)) (atRow hα hi j).phaseDensity atTop (Icc l M))
    (hg : TendstoUniformlyOn (fun n => deriv (G n)) (atRow hα hi k).phaseDensity atTop (Icc l M))
    (H : ℝ) :
    ∃ E : Finset ℝ, ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ x y : ℝ,
      Near (F n) (G n) l M (m n) (2/m n) x →
      Near (F n) (G n) l M (m n) (2/m n) y →
      x ≠ y → (m n:ℝ)*dist x y ≤ H → ∃ a ∈ E, |x-a| < r := by
  classical
  obtain ⟨b,C₁,hb,hC₁,h1⟩ := phaseDerivative_bounds hα hi j hM hf
  obtain ⟨d,C₂,hd,_,h2⟩ := phaseDerivative_bounds hα hi k hM hg
  let C := max C₁ C₂
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  obtain ⟨B,hB⟩ := exists_nat_gt ((H+2)*C)
  have hfin := finite_phaseEqualities hα hi hne.symm (D:=labels B)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  let E := hfin.toFinset
  refine ⟨E,?_⟩
  intro r hr
  let K := Icc l M ∩ ⋂ a ∈ E, {x : ℝ | r ≤ |x-a|}
  have hk : IsCompact K := isCompact_Icc.inter_right
    (isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
  have hp : K ⊆ Ici 0 := fun _ hx => hl.le.trans hx.1.1
  have hdis : Disjoint K (phaseEqualities (atRow hα hi k) (atRow hα hi j) (labels B)) := by
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have hu : x ∈ E := hfin.mem_toFinset.mpr hx'
    have hv : r ≤ |x-x| := mem_iInter₂.mp hx.2 x hu
    exact hr.not_ge (by simpa using hv)
  obtain ⟨ε,hε,haway⟩ := away_phaseEqualities _ _ hk hp hdis
  let A := 2*(B:ℝ)+2*C^2
  have hA : 0 ≤ A := by unfold A; positivity
  let δ := min 1 (ε/(A+1))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hsmall : A*δ < ε := by
    have ht := (le_div_iff₀ (show 0 < A+1 by positivity)).mp
      (show δ ≤ ε/(A+1) from min_le_right _ _)
    linarith
  have ht : Tendsto (fun i => 2/(m i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  filter_upwards [h1,h2,ht.eventually_lt_const hδ,hm.eventually (eventually_gt_atTop 0),
    onInterval_eventually hf (phaseDensity_continuous _) (H+3) hδ hm,
    onInterval_eventually hg (phaseDensity_continuous _) (H+3) hδ hm]
    with i h₁ h₂ hs hn h₃ h₄ x y hx hy hxy hu
  have hc₁ : OnInterval (F i) l M C := fun z hz =>
    ⟨hb.trans (h₁ z hz).1,(h₁ z hz).2.trans (le_max_left _ _)⟩
  have hc₂ : OnInterval (G i) l M C := fun z hz =>
    ⟨hd.trans (h₂ z hz).1,(h₂ z hz).2.trans (le_max_right _ _)⟩
  have enlarge {z} (h : Near (F i) (G i) l M (m i) (2/m i) z) :
      Near (F i) (G i) l M (m i) δ z := by
    obtain ⟨hz,hz',w,hw,hw',ht⟩ := h
    exact ⟨hz,hz',w,hw,hw',ht.trans hs.le⟩
  by_contra! h
  have hxK : x ∈ K := ⟨hx.1,mem_iInter₂.mpr fun a ha => h a ha⟩
  obtain ⟨p,hp',hc⟩ := close_pair (Nat.cast_pos.mpr hn) hδ.le (min_le_left _ _)
    hB.le hc₁ hc₂ (enlarge hx) (enlarge hy) hxy hu (h₃ x hx.1) (h₄ x hx.1)
  exact hsmall.not_ge ((haway p hp' x hxK).trans hc)

end XXZ.Step70.Angles.Booking

end
