import XXZ.PhaseThreeChartIFT
import XXZ.PhaseThreeGlueLimits
noncomputable section
section
-- Read
/-! Transport between the coefficient topology of the compactness
argument and ordinary limits in the analytic charts. -/
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step61.Nearby.Glue
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary Chart
variable {n m d k r : ℕ} {η : ℕ → ℂ} {R : ℂ[X]} {y : Limit.Point n}

theorem read_raw {φ : ℕ → ℕ} {b : ∀ i, At m r y (η (φ i))} {v : Values k r}
    (hm : 0 < m) (hr : r ≤ k) (hR : R.Monic) (hD : R.natDegree=n-k*m)
    (h : Raw d η m r y φ b R v) (w : Normal n m k r) :
    Tendsto (fun i => measured m r (b i)) atTop
      (𝓝 (raw w d (angle d m,origin n m R v))) := by
  obtain ⟨ha,hq,ht⟩ := h
  have h0 := (origin_data hR hD hm hr d v).2
  have he : raw w d (angle d m,origin n m R v) =
      coord (n-r*m) (n+r*m) (Auxiliary.scalar v) (R*(first v).comp (orbitLambda m d))
        (R*(centerV (n-r*m) m d R v).comp (orbitLambda m d)) := by
    simp only [companion] at h0
    unfold raw qMove tMove q0 t0
    rw [h0]
    simp only [origin,map_zero,mul_zero,add_zero,monic_take hR hD]
  rw [he]
  apply tendsto_pi_nhds.mpr
  rintro (i|i)
  · exact hq.2 i
  simp only [measured,coord,Sum.elim_inr]
  by_cases hi : i.val=n-r*m
  · simpa only [ite_eq_left hi] using ha
  · simpa only [ite_eq_right hi] using ht.2 i.val

theorem recover (hm : 2 ≤ m) (hd : d.Coprime m) (hη : ∀ i, 0 < (η i).re)
    (he : Tendsto η atTop (𝓝 (angle d m))) :
    Recover m d r η y := by
  intro φ hφ b k R f v hr hk hR hD ho _ _ _ hf hc h
  have hm' : 0 < m := by omega
  let x := origin n m R v.val
  have hR' : monic x.1 = R := monic_take hR hD
  obtain ⟨w,ht,-⟩ := choose_chart (y:=y) hm hd hk hr x rfl hc (by rw [hR'];exact ho)
  obtain ⟨a,u,ha,h₀,-,-,-⟩ := exhaust hm hd hk hr (fun i => hη (φ i))
    (he.comp hφ.tendsto_atTop) w x rfl ht hc b (read_raw hm' hr hR hD h w)
  obtain ⟨z,hz,h₁,h₂⟩ := limiting_solution hm hd hk hr w a h₀
  have h₃ := congrArg Prod.fst ha
  change a.1 = x.1 at h₃
  have h₄ := congrArg (fun a => a.2.1) ha
  change a.2.1 = v.val at h₄
  refine ⟨⟨z,hz⟩,?_,?_⟩
  · exact h₁.trans ((congrArg monic h₃).trans hR')
  · exact h₂.trans ((congrArg centerPolynomial h₄).trans hf)

theorem unique (hm : 2 ≤ m) (hd : d.Coprime m) (hη : ∀ i, 0 < (η i).re)
    (he : Tendsto η atTop (𝓝 (angle d m)))
    (hs : Source m d η (system n m d) y) :
    Unique m d r η y := by
  rintro ⟨⟨k,hl⟩,a,v⟩ φ hφ b b' hb hb'
  have hk' := Nat.le_of_lt_succ hl
  have hm' : 0 < m := by omega
  have hk := (Nat.le_div_iff_mul_le hm').mp hk'
  have hr : r ≤ k := v.property.1
  have had := hs.2.1 k hk' a
  have hc := Limit.local_coprime ((Nat.le_mul_of_pos_right k hm').trans hk) a.val had v
  obtain ⟨hR,hD⟩ := core_deg m k a.val
  let x := origin n m (core m k a.val) v.val
  have hR' : monic x.1 = core m k a.val := monic_take hR hD
  obtain ⟨w,ht,-⟩ := choose_chart (y:=y) hm hd hk hr x rfl hc (by rw [hR'];exact had.1)
  exact unique_fibre hm hd hk hr ((hs.1 0).2 k hk') (fun i => hη (φ i))
    (he.comp hφ.tendsto_atTop) x rfl ht hc b b'
    (read_raw (φ:=φ) (b:=b) (v:=v.val) hm' hr hR hD hb w)
    (read_raw (φ:=φ) (b:=b') (v:=v.val) hm' hr hR hD hb' w)

end XXZ.Step61.Nearby.Glue

end
section
-- Make

/-! Read the limiting data of a constructed branch, including its
normalization at the exceptional coefficient. -/
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step61.Nearby.Glue
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary Chart
variable {n m d k r : ℕ} {η : ℕ → ℂ} {R : ℂ[X]} {y : Limit.Point n}

theorem poly_converges {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {u : ℕ → E} {P : E → ℂ[X]} {Q : ℕ → ℂ[X]}
    (h : Chart.Family P x) (hu : Tendsto u atTop (𝓝 x))
    (hq : ∀ᶠ i in atTop, P (u i)=Q i) :
    Converges Q (P x) := by
  obtain ⟨N,hd⟩ := h.bounded
  refine ⟨⟨N,?_⟩,fun i => ((h.coeff i).continuousAt.tendsto.comp hu).congr' ?_⟩
  · filter_upwards [hq] with j hj
    rw [←hj];exact hd _
  filter_upwards [hq] with j hj
  exact congrArg (fun p => p.coeff i) hj

set_option maxHeartbeats 1700000 in
theorem make_raw (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n) (hr : r ≤ k)
    (hη : ∀ i, 0 < (η i).re) (he : Tendsto η atTop (𝓝 (angle d m)))
    (w : Normal n m k r) (a : Param n m k r) {u : ℕ → Param n m k r}
    (hu : Tendsto u atTop (𝓝 a)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (b : ∀ i, At m r y (η i))
    (hb : ∀ᶠ i in atTop, recoverAt w d (η i) (u i) = (b i).val) :
    Raw d η m r y φ (fun i => b (φ i)) (monic a.1) a.2.1 := by
  have hm' : 0 < m := by omega
  have hs : sinh (angle d m) ≠ 0 := by simpa using angle_regular hm' hd 1 (by omega) hm
  let z := (angle d m,a)
  have h : AnalyticAt ℂ (Prod.snd : ℂ × Param n m k r → _) z := analyticAt_snd
  have ht : Tendsto (fun i => (η (φ i), u (φ i))) atTop (𝓝 z) :=
    (he.prodMk_nhds hu).comp hφ.tendsto_atTop
  have hc : AnalyticAt ℂ (fun u : ℂ × Param n m k r => u.2.2.1) z :=
    analyticAt_fst.comp (analyticAt_snd.comp h)
  have hδ := Family.delta (η:=Prod.fst) (x:=z) analyticAt_fst hs m
  have hQ := (Family.q0_at h d).add (Family.constMul hδ (Family.left_at w h))
  have hT := (Family.t0_at h hm' (η:=Prod.fst) (d:=d) analyticAt_fst rfl).add
    (Family.constMul hδ (Family.right_at w h))
  have hd' := delta_zero hm' d
  refine ⟨?_,?_,?_⟩
  · apply ((Family.scalar_at hc).continuousAt.tendsto.comp ht).congr'
    filter_upwards [hφ.tendsto_atTop.eventually hb] with i hi
    rw [←hi]
    exact (decoded hm' (hη (φ i)) hk hr w d _).1.symm
  · have h₁ : qMove w d (δ m (angle d m)) a =
        monic a.1*(first a.2.1).comp (orbitLambda m d) := by simp [qMove,q0,hd']
    rw [←h₁]
    refine poly_converges (x:=z) (P:=fun t : ℂ × Param n m k r => qMove w d (δ m t.1) t.2) hQ ht ?_
    filter_upwards [hφ.tendsto_atTop.eventually hb] with i hi
    rw [←hi]
    exact (decoded hm' (hη (φ i)) hk hr w d _).2.1.symm
  · have h₂ : tMove w d (angle d m) (δ m (angle d m)) a =
        monic a.1*(centerV (n-r*m) m d (monic a.1) a.2.1).comp (orbitLambda m d) := by
      simp [tMove,t0,v0,moveV,deform_origin hm' hr,centerV,hd']
    rw [←h₂]
    refine poly_converges (x:=z) (P:=fun t : ℂ × Param n m k r => tMove w d t.1 (δ m t.1) t.2) hT ht ?_
    filter_upwards [hφ.tendsto_atTop.eventually hb] with i hi
    rw [←hi]
    exact (decoded hm' (hη (φ i)) hk hr w d _).2.2.symm

theorem select_at (hm' : 0 < m) (hη : ∀ i, 0 < (η i).re)
    (hs : Source m d η (system n m d) y) (hk' : k ≤ n/m) (hr : r ≤ k)
    (w : Normal n m k r) (u : ℕ → Param n m k r)
    (heq : ∀ᶠ i in atTop, output w d (η i,u i) = target y) :
    ∃ b : ∀ i, At m r y (η i), ∀ᶠ i in atTop, recoverAt w d (η i) (u i) = (b i).val := by
  classical
  have hk := (Nat.le_div_iff_mul_le hm').mp hk'
  let g := fun i => recoverAt w d (η i) (u i)
  have hhx := fun i : ℕ => inhabited_at (r:=r) hm' (hr.trans hk') hη hs i
  let b (i : ℕ) : At m r y (η i) :=
    if h : output w d (η i,u i) = target y then
      ⟨g i,(output_iff hm' (hη i) hk hr w d (u i) y).mp h⟩
    else Classical.choice (hhx i)
  have hb : ∀ᶠ i in atTop, recoverAt w d (η i) (u i) = (b i).val := by
    filter_upwards [heq] with i hi
    simp only [b,dite_eq_left hi,g]
  exact ⟨b,hb⟩

theorem lift_chart (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n) (hr : r ≤ k)
    (x : Param n m k r) (a : Limit.Point n) (hz : x.2.2 = 0)
    (hc : IsCoprime (first x.2.1) (second ordinary x.2.1))
    (ha : HasSiteValue m d k a y) (he : monic x.1 = core m k a)
    (ho : NoOrbit (orbitLambda m d) (core m k a))
    (hf : centerPolynomial x.2.1 = Limit.monicValue 0 (2*k) a) :
    ∃ (p : Param n m k r) (w : Normal n m k r),
      TransverseAt d (monic x.1) (first x.2.1) (companion d x) w ∧
      scaleParam 0 p = x ∧ output w d (angle d m,p) = target y ∧
      monic p.1 = core m k a ∧ p.2.1 = x.2.1 := by
  obtain ⟨w,ht,hg⟩ := choose_chart (y:=y) hm hd hk hr x hz hc (he.symm ▸ ho)
  obtain ⟨p,hp,hf⟩ := hg a ha he.symm hf.symm
  have hu := congrArg Prod.fst hp
  change p.1 = x.1 at hu
  have hv := congrArg (fun z => z.2.1) hp
  exact ⟨p,w,ht,hp,hf,(congrArg monic hu).trans he,hv⟩

theorem pick_chart (hm : 2 ≤ m) (hd : d.Coprime m)
    (hs : Source m d η (system n m d) y) (hk' : k ≤ n/m)
    (a : Limit.Solutions (system n m d k) y)
    (v : localFibre k r (Limit.segment n k r a.val)) :
    ∃ (x p : Param n m k r) (w : Normal n m k r),
      TransverseAt d (monic x.1) (first x.2.1) (companion d x) w ∧
      scaleParam 0 p = x ∧ output w d (angle d m,p) = target y ∧
      monic p.1 = core m k a.val ∧ p.2.1 = v.val := by
  have hm' : 0 < m := by omega
  have hk := (Nat.le_div_iff_mul_le hm').mp hk'
  have hr : r ≤ k := v.property.1
  have hkn := (Nat.le_mul_of_pos_right k hm').trans hk
  have had := hs.2.1 k hk' a
  have hc := Limit.local_coprime (r:=r) hkn a.val had v
  obtain ⟨hR,hD⟩ := core_deg m k a.val
  let x := origin n m (core m k a.val) v.val
  have hR' : monic x.1 = core m k a.val := monic_take hR hD
  exact ⟨x,lift_chart (y:=y) hm hd hk hr x a.val rfl hc a.property hR' had.1
    (Limit.center_eq (r:=r) hkn a.val v)⟩

set_option maxHeartbeats 380000 in
theorem produce (hm : 2 ≤ m) (hd : d.Coprime m) (hη : ∀ i, 0 < (η i).re)
    (he : Tendsto η atTop (𝓝 (angle d m)))
    (hs : Source m d η (system n m d) y) :
    Produce m d r η y := by
  classical
  rintro ⟨⟨k,hl⟩,a,v⟩
  have hk' := Nat.le_of_lt_succ hl
  have hm' : 0 < m := by omega
  have hk := (Nat.le_div_iff_mul_le hm').mp hk'
  have hr : r ≤ k := v.property.1
  obtain ⟨x,p,w,ht,hp,ho,h₁,h₂⟩ := pick_chart (r:=r) hm hd hs hk' a v
  obtain ⟨u,hu,heq,-⟩ := scaled_solution (y:=y) (w:=w) (x:=x) hm hd hk hr ((hs.1 0).2 k hk') he ht p hp ho
  obtain ⟨b,hb⟩ := select_at hm' hη hs hk' hr w u heq
  refine ⟨b,fun φ hφ => ?_⟩
  have hh := make_raw (y:=y) hm hd hk hr hη he w p hu hφ b hb
  rw [h₁,h₂] at hh
  exact hh

theorem all_local (hm : 2 ≤ m) (hd : d.Coprime m) (hη : ∀ i, 0 < (η i).re)
    (he : Tendsto η atTop (𝓝 (angle d m))) (hs : Source m d η (system n m d) y) :
    Local m d η y :=
  fun _ _ => ⟨produce hm hd hη he hs,unique hm hd hη he hs,recover hm hd hη he⟩

end XXZ.Step61.Nearby.Glue

end
