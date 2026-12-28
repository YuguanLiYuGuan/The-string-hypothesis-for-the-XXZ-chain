import XXZ.PhaseFourSiteXXXPoly

/-! Step 60, isotropic §3. Pass the adjacent exchange and the
last sign change to the rational double row. Along a pure
coefficient direction only one cycle of shifts is needed. -/
noncomputable section
open Complex Matrix Filter Polynomial
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step37 Bethe

variable {L M n : ℕ} {j k : Fin L} {v : ℂ}

theorem commute (M : ℕ) (θ : Fin L → ℂ) (u v : ℂ) :
    Commute (transfer M θ u) (transfer M θ v) := by
  have hu := scaled_limit M θ u
  have hv := scaled_limit M θ v
  change _ * _ = _ * _
  apply tendsto_nhds_unique_of_eventuallyEq (hu.mul hv) (hv.mul hu)
  filter_upwards [sinh_regular] with z hz
  exact (inhomogeneousSectorTransfer_commute _ _ _ hz _ _ _).eq

def checked (M : ℕ) (j k : Fin L) (v : ℂ) : Matrix (Sector L M) (Sector L M) ℂ :=
  fun s t => (v+1)⁻¹ * (if sectorBits s j = sectorBits s k then
    (v+1)*basisAmplitude t (sectorBits s) else
    v*basisAmplitude t (sectorBits s ∘ Equiv.swap j k)+basisAmplitude t (sectorBits s))

theorem checked_zero (M : ℕ) (j k : Fin L) : checked M j k 0 = 1 := by
  ext s t
  simp [checked,sectorBasis_entry]

theorem checked_limit (M : ℕ) (j k : Fin L) {f : ℂ → ℂ}
    (hf : HasDerivAt f v 0) (h0 : f 0 = 0) (hv : v+1 ≠ 0) :
    Tendsto (fun z => checkedR M j k z (f z)) (𝓝[≠] (0:ℂ)) (𝓝 (checked M j k v)) := by
  have ha := sinh_ratio (hf.add (hasDerivAt_id' _)) (by simp [h0])
  have hb := sinh_ratio hf h0
  apply tendsto_pi_nhds.mpr
  intro s
  apply tendsto_pi_nhds.mpr
  intro t
  simp only [checked,checkedR,Matrix.smul_apply,smul_eq_mul,sectorPart,rawChecked_entry]
  apply (ha.inv₀ hv).mul
  split
  · exact ha.mul tendsto_const_nhds
  exact (hb.mul tendsto_const_nhds).add tendsto_const_nhds

theorem checked_analytic (M : ℕ) (j k : Fin L) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) :
    AnalyticAt ℂ (fun z => checked M j k (f z)) 0 := by
  have ha := hf.add (analyticAt_const (v:=1))
  apply matrix_analyticAt_of_entries
  intro s t
  simp only [checked]
  apply (ha.inv (by simp [h0])).mul
  split
  · exact ha.mul analyticAt_const
  exact (hf.mul analyticAt_const).add analyticAt_const

theorem linear (x : ℂ) : HasDerivAt (fun z : ℂ => z*x) x 0 := by
  simpa using (hasDerivAt_id' (0:ℂ)).mul_const x

theorem adjacent (M : ℕ) (hjk : j.val+1=k.val) (θ : Fin L → ℂ)
    (hn : θ k - θ j + 1 ≠ 0) (u : ℂ) :
    transfer M (θ ∘ Equiv.swap j k) u * checked M j k (θ k - θ j) =
      checked M j k (θ k - θ j) * transfer M θ u := by
  let δ := fun z i => z * θ i
  have h (i) : δ 0 i = 0 ∧ HasDerivAt (fun z => δ z i) (θ i) 0 :=
    ⟨zero_mul _,linear _⟩
  have h1 := transfer_limit M (δ:=fun z => δ z ∘ Equiv.swap j k)
    (θ:=θ ∘ Equiv.swap j k) (fun i => h _) u
  have h2 := transfer_limit M h u
  have h3 := checked_limit M j k ((h k).2.sub (h j).2) (by simp [δ]) hn
  apply tendsto_nhds_unique_of_eventuallyEq (h1.mul h3) (h3.mul h2)
  filter_upwards [sinh_regular] with z hz
  exact inhomogeneousSectorTransfer_adjacent M hjk hz (δ z) (z*u)

theorem last_sign (M : ℕ) (hj : j.val+1=L) (θ : Fin L → ℂ) (u : ℂ) :
    transfer M (Function.update θ j (-θ j)) u = transfer M θ u := by
  let δ := fun z i => z * θ i
  have h (i) : δ 0 i = 0 ∧ HasDerivAt (fun z => δ z i) (θ i) 0 :=
    ⟨zero_mul _,linear _⟩
  let δ' := fun z => Function.update (δ z) j (-δ z j)
  let θ' := Function.update θ j (-θ j)
  have h' (i) : δ' 0 i = 0 ∧ HasDerivAt (fun z => δ' z i) (θ' i) 0 := by
    by_cases e : i = j
    · subst i
      simp only [δ',θ',Function.update_self]
      exact ⟨by rw [(h j).1,neg_zero],(h j).2.neg⟩
    simp only [δ',θ',Function.update_of_ne e]
    exact h i
  apply tendsto_nhds_unique_of_eventuallyEq (transfer_limit M h' u) (transfer_limit M h u)
  filter_upwards with z
  exact inhomogeneousSectorTransfer_last_sign M j hj z (z*u) (δ z)

theorem cycle (M : ℕ) (p : Fin L) (δ : ℂ → Fin L → ℂ)
    (hδ : ∀ i, AnalyticAt ℂ (fun t => δ t i) 0) (h0 : ∀ i, δ 0 i = 0) :
    ∃ U : ℂ → Matrix (Sector L M) (Sector L M) ℂ, U 0 = 1 ∧ AnalyticAt ℂ U 0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ), ∀ u,
        transfer M (fcShiftCycle p (δ t)) u * U t = U t * transfer M (δ t) u := by
  suffices go : ∀ m (p : Fin L), L ≤ p.val + m → ∀ (d : ℂ → Fin L → ℂ),
      (∀ i, AnalyticAt ℂ (fun t => d t i) 0) → (∀ i, d 0 i = 0) →
        ∃ U : ℂ → Matrix (Sector L M) (Sector L M) ℂ, U 0 = 1 ∧ AnalyticAt ℂ U 0 ∧
          ∀ᶠ t in 𝓝 (0:ℂ), ∀ u,
            transfer M (fcShiftCycle p (d t)) u * U t = U t * transfer M (d t) u from
    go L p (by omega) δ hδ h0
  intro m
  induction m with
  | zero => intro p hp; omega
  | succ m ih =>
    intro p hp d hd hz
    by_cases h : p.val + 1 < L
    · let q : Fin L := ⟨p.val + 1,h⟩
      have hpq : p.val + 1 = q.val := rfl
      obtain ⟨V,hV0,hV,hT⟩ := ih q (by omega) (fun t => d t ∘ Equiv.swap p q)
        (fun i => hd _) (fun i => hz _)
      let A := fun t => checked M p q (d t q - d t p)
      have hr : AnalyticAt ℂ A 0 :=
        checked_analytic M p q ((hd q).sub (hd p)) (by simp [hz])
      have hr0 : A 0 = 1 := by simp [A,hz,checked_zero]
      refine ⟨fun t => V t * A t, by simp [hV0,hr0], hV.mul hr, ?_⟩
      have ha := ((hd q).sub (hd p)).add (analyticAt_const (v:=1))
      filter_upwards [hT,ha.continuousAt.eventually_ne (show d 0 q-d 0 p+1 ≠ 0 by simp [hz])] with t ht hn u
      rw [fcShiftCycle_step hpq,← mul_assoc,ht,mul_assoc,
        show transfer M (d t ∘ Equiv.swap p q) u * A t =
          A t * transfer M (d t) u from adjacent M hpq (d t) hn u,mul_assoc]
    · have he : p.val + 1 = L := by omega
      refine ⟨fun _ => 1,rfl,analyticAt_const,?_⟩
      filter_upwards with t u
      rw [fcShiftCycle_last p he,last_sign M he,mul_one,one_mul]

end XXZ.Step61.Site.XXX

end

noncomputable section
open Complex Matrix Filter Polynomial
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step37 Bethe

variable {L M n : ℕ}

def sites (θ : Fin L → ℂ) : ℂ[X] := ∏ j, (X-C (θ j ^2))

def curve (p : Fin L) (ζ t : ℂ) (j : Fin L) := sinh (fcDirectionCurve p ζ t j)

theorem curve_poly (p : Fin L) (ζ : ℂ) (j : Fin L) : Poly 1 (fun t => curve p ζ t j) := by
  by_cases hj : j < p
  · simp only [curve,fcDirectionCurve,ite_eq_left hj,sinh_zero]
    exact Poly.const _ _
  simp only [curve,fcDirectionCurve,ite_eq_right hj,fcDirectionShift_sinh]
  exact ((Poly.const 0 _).mul Poly.id).mono (by omega)

theorem curve_zero (p : Fin L) (ζ : ℂ) : curve p ζ 0 = 0 := by
  funext j
  simp [curve,fcDirectionCurve_zero]

theorem curve_sites (p : Fin L) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2*(L-p.val))) (t : ℂ) :
    sites (curve p ζ t) = X^L - C (t^(2*(L-p.val)))*X^p.val :=
  fcDirectionCurve_product _ hζ _

theorem curve_cycle (p : Fin L) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2*(L-p.val))) :
    ∀ᶠ t in 𝓝 (0:ℂ), curve p ζ (ζ*t) = fcShiftCycle p (curve p ζ t) := by
  filter_upwards [fcDirectionCurve_cycle_of_primitive p hζ] with t ht
  funext j
  rw [curve,ht]
  simp only [fcShiftCycle,curve]
  split
  · rfl
  split <;> simp

theorem direction (M : ℕ) (p : Fin L) :
    ∃ d : ℕ, 0 < d ∧ ∃ ζ : ℂ, IsPrimitiveRoot ζ d ∧ ∃ θ : ℂ → Fin L → ℂ,
      (∀ i, Poly 1 (fun t => θ t i)) ∧ θ 0 = 0 ∧
      (∀ t, sites (θ t) = X^L-C (t^d)*X^p.val) ∧
      ∃ U : ℂ → Matrix (Sector L M) (Sector L M) ℂ, U 0 = 1 ∧ AnalyticAt ℂ U 0 ∧
        ∀ᶠ t in 𝓝 (0:ℂ), ∀ u,
          transfer M (θ (ζ*t)) u * U t = U t * transfer M (θ t) u := by
  have hd : 0 < 2*(L-p.val) := by omega
  let ζ := Complex.exp (2*Real.pi*I/((2*(L-p.val):ℕ):ℂ))
  have hζ : IsPrimitiveRoot ζ (2*(L-p.val)) := Complex.isPrimitiveRoot_exp _ hd.ne'
  obtain ⟨U,h0,ha,he⟩ := cycle M p (curve p ζ) (fun i => (curve_poly p ζ i).analytic _)
    (fun i => congrFun (curve_zero p ζ) i)
  refine ⟨_,hd,ζ,hζ,_,curve_poly p ζ,curve_zero p ζ,curve_sites p hζ,U,h0,ha,?_⟩
  filter_upwards [curve_cycle p hζ,he] with t ht hu
  rw [ht]
  exact hu

end XXZ.Step61.Site.XXX

end

