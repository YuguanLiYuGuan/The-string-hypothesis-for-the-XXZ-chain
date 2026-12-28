import XXZ.PhaseThreeRadiusOperator

/-! Step 28 real §6. At every positive real anchor the specialization
argument of FcReadFull gives distinct joint values of fcRead. Retain
these values on the simultaneous basis of PhaseThreeImaginary, then
recover the corresponding reciprocal polynomials. -/
noncomputable section
open Polynomial Matrix Complex Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Arithmetic.Exterior
open Step33 Step37 Step37.FcWronskian Step61.Fixed.Comparison

variable {n : ℕ} {a : ℝ}

private theorem Q_eq_of_A_eq {x y : Index n → ℂ}
    (h : FcWronskian.A n x = FcWronskian.A n y) : Q n x = Q n y := by
  rw [A_centered,A_centered] at h
  have hh := mul_left_cancel₀ (show C ((4:ℂ)^n) ≠ 0 by simp) h
  by_contra ne
  have hx := (Q_leading n x).2.le
  have hy := (Q_leading n y).2.le
  have hd := (natDegree_sub_le _ _).trans (max_le hx hy)
  apply centered_ne (sub_ne_zero.mpr ne) hd
  apply eq_of_infinite_eval_eq
  apply frequently_cofinite_iff_infinite.mp
  apply Filter.Eventually.frequently
  filter_upwards [eventually_cofinite_ne (0 : ℂ)] with z hz
  rw [centered_eval hd hz,eval_sub,mul_sub,← centered_eval hx hz,
    ← centered_eval hy hz,hh,sub_self,eval_zero]

theorem A_injective (ha : 0 < a) {x y : Index n → ℂ}
    (hm : mapCoeff n (cosh a) x = mapCoeff n (cosh a) y)
    (h : FcWronskian.A n x = FcWronskian.A n y) : x = y := by
  have eq (i : Fin n) : x (.inl i) = y (.inl i) := by
    have he := congrArg (fun p : ℂ[X] => p.coeff i.val) (Q_eq_of_A_eq h)
    simpa only [Q,input_low,Function.comp_apply] using he
  apply fc_pivots_eq (Real.one_lt_exp_iff.mpr ha)
  · intro j _
    rw [eq,sub_self,mul_zero]
  · intro _ j hgt
    let z := cosh (a:ℂ)
    let u := mapCoeff n z y
    let f (w : Index n → ℂ) := Sum.elim
      (Sum.elim (Sum.elim u (fun _ : Unit => (0:ℂ))) (fun k => w (.inl k)))
      (fun k : {k : Fin n // j < k} => w (.inr k.val))
    have hf : f x = f y := by
      funext i
      rcases i with ((i | k) | l)
      · rfl
      · exact eq k
      · exact hgt l.val l.property
    have hv (w : Index n → ℂ) (hw : mapCoeff n z w = u) :
        (tExpr z j).eval (f w) = (fcTPivot (Real.exp a) j : ℂ) * w (.inr j) := by
      have hh := reduce_trunc z n (remainderT j w) j (remainderT_high j w)
      rw [remainderT_at] at hh
      exact (tExpr_eval z j w u (fun _ : Unit => 0) hw).trans
        (divided_pivot j ha _ _ _ hh (reduce_head _ n 1 _))
    rw [mul_sub,← hv x hm,← hv y rfl,hf,sub_self]

set_option maxHeartbeats 850000 in
private theorem read_simple (n : ℕ) (ha : 0 < a) :
    ∃ (p : FcRead n) (r : Word n → Word n → ℂ) (w : Word n → Index n → ℂ),
      0 ∈ closure {θ | fcReadEigen n a p θ} ∧
      (∀ i, r i ≠ 0) ∧ Function.Injective w ∧
      ∀ i j, fcRead n a p 0 j *ᵥ r i = w i j • r i := by
  classical
  obtain ⟨p,hp⟩ := fc_read_eigen_at_sites ha (paired_physical n ha)
  have hg : closure {θ | fcReadGood n a p θ} ∈ 𝓝 0 := by
    refine Filter.mem_of_superset hp (closure_mono ?_)
    rintro θ ⟨v,w,τ,hv,hw,hs,_,_,he⟩
    exact ⟨v,w,hv,hw,hs,he⟩
  obtain ⟨c,hc,ht⟩ := mem_closure_iff_seq_limit.mp (mem_of_mem_nhds hg)
  choose v w hv hw hf he using (show ∀ m, ∃ (v : Word n → Word n → ℂ) (w : Word n → Index n → ℂ),
      (∀ i, v i ≠ 0) ∧ Function.Injective w ∧
      (∀ i, mapCoeff n (cosh a) (w i) = fcSiteCoordinates n (c m)) ∧
      ∀ i j, fcRead n a p (c m) j *ᵥ v i = w i j • v i from hc)
  let v' := fun m i => ‖v m i‖⁻¹ • v m i
  have hv' (m i) : ‖v' m i‖ = 1 := by
    unfold v'
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv m i))]
  have he' (m i j) : fcRead n a p (c m) j *ᵥ v' m i = w m i j • v' m i := by
    unfold v'
    rw [mulVec_smul,he,smul_comm]
  obtain ⟨r,b,hr,hb,hj⟩ := fc_specialize_shifts
    (mapCoeff n (cosh a)) (fcRead n a p) 0 c v' w
    (fun j => (fcRead_continuous n a p j).continuousAt)
    ht hv' he' hw (fun m i j => (hf m i).trans (hf m j).symm) (fcRead_local ha p hg)
  exact ⟨p,r,b,mem_of_mem_nhds hp,hr,hb,hj⟩

private theorem on_basis {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℂ (ι → ℂ)) (B : κ → Matrix ι ι ℂ)
    (hb : ∀ j i, ∃ μ : ℂ, B j *ᵥ v i = μ • v i)
    (r : ι → ℂ) (w : κ → ℂ) (hr : r ≠ 0) (he : ∀ j, B j *ᵥ r = w j • r) :
    ∃ i, ∀ j, B j *ᵥ v i = w j • v i := by
  have hn : v.repr r ≠ 0 := (map_ne_zero_iff v.repr v.repr.injective).mpr hr
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hn
  change v.repr r i ≠ 0 at hi
  refine ⟨i,fun j => ?_⟩
  choose μ hμ using hb j
  have ht : ∑ k, v.repr r k • μ k • v k = w j • r := by
    simp_rw [← hμ,← mulVec_smul]
    rw [← mulVec_sum,v.sum_repr,he]
  have hs := congrArg (v.coord i) ht
  simp [map_sum,map_smul,Module.Basis.coord_apply, Finsupp.single_apply,
    smul_eq_mul] at hs
  rw [hμ, mul_right_cancel₀ hi (show μ i * v.repr r i = w j * v.repr r i by
    rw [mul_comm]; exact hs)]

theorem anchor (n : ℕ) (ha : 0 < a) :
    ∃ P : Word n → ℂ[X], Function.Injective P ∧ ∀ i, PhysicalLine n a (P i) := by
  obtain ⟨p,r,w,hp,hr,hw,he⟩ := read_simple n ha
  have hg : 0 ∈ closure {θ | fcReadGood n a p θ} := by
    refine closure_mono ?_ hp
    rintro θ ⟨v,w,τ,hv,hw,hs,_,_,he⟩
    exact ⟨v,w,hv,hw,hs,he⟩
  have hm (i) : mapCoeff n (cosh a) (w i) = fcSiteCoordinates n 0 := by
    funext j
    have hx := ((expressions n (cosh a) j).eigen (l := 0) (by intro; simp) (he i)).2
    rw [fcRead_identity p 0 hg j,smul_mulVec,one_mulVec,←mapCoeff_eq] at hx
    exact (smul_left_injective ℂ (hr i) hx).symm
  refine ⟨fun i => FcWronskian.A n (w i),
    fun i j eq => hw (A_injective ha ((hm i).trans (hm j).symm) eq),?_⟩
  intro i
  obtain ⟨v,hv⟩ := fc_real_basis n (2*Real.cosh a)
  obtain ⟨k,hk⟩ := on_basis v (fcRead n a p 0)
    (fun j => hv _ (fcRead_mem ha p j)) _ _ (hr i) (he i)
  have ht (u : ℂ) : Step60.Fusion.T n a u ∈ fcAlgebra n ((2*Real.cosh a : ℝ) : ℂ) := by
    rw [ofReal_mul,ofReal_ofNat,ofReal_cosh]
    exact fc_homogeneous_complex_mem n (sinh_ne (norm_exp_small ha)) u
  choose τ hτ using fun u => hv _ (ht u) k
  obtain ⟨mon,deg,org⟩ := A_leading n (w i)
  refine ⟨v k,τ,v.ne_zero k,hτ,mon,deg,by rwa [← coeff_zero_eq_eval_zero],?_⟩
  have hτ' : ∀ u : FcParameter, Step60.Fusion.T n a u.val *ᵥ v k = τ u.val • v k :=
    fun u => hτ _
  have hs := read_solve ha hp (v.ne_zero k) hτ' hk
  intro y
  rw [value_real n ha]
  exact A_eigen ha hs hτ' y

end XXZ.Arithmetic.Exterior
