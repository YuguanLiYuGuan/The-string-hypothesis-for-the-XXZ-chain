import XXZ.PhaseThreeChartCenter

/-! Compactness for the *actual* nearby fibres, with the centre
coordinate already present. No choice of the ordered roots of Q. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step61.Nearby
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m r d : ℕ} {y : Limit.Point n} {η : ℕ → ℂ} {F : ℕ → Limit.Eqns n}

abbrev At (m r : ℕ) (y : Limit.Point n) (u : ℂ) :=
  Fibre (atSite (cosh u) n (r*m)) (Limit.segment n n (r*m) y)

theorem compact (hm : 2 ≤ m) (hd : d.Coprime m) (hr : r*m ≤ n)
    (hη : ∀ i, 0 < (η i).re) (he : Tendsto η atTop (𝓝 (angle d m)))
    (hs : Source m d η F y) (x : ∀ i, At m r y (η i)) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (R f : ℂ[X])
      (v : localFibre k r (Limit.segment k k r (Dimension.low k f))),
      StrictMono φ ∧ r ≤ k ∧ k*m ≤ n ∧
      R.Monic ∧ R.natDegree=n-k*m ∧ NoOrbit (orbitLambda m d) R ∧
      f.Monic ∧ f.natDegree=2*k ∧ Dimension.Admissible k f ∧
      centerPolynomial v.val = f ∧ IsCoprime (first v.val) (second ordinary v.val) ∧
      Tendsto (fun i => Auxiliary.scalar (x (φ i)).val) atTop (𝓝 (Auxiliary.scalar v.val)) ∧
      Converges (fun i => first (x (φ i)).val) (R*(first v.val).comp (orbitLambda m d)) ∧
      Converges (fun i => C (δ m (η (φ i))) * secondAt (η (φ i)) (x (φ i)).val)
        (R*(Chart.centerV (n-r*m) m d R v.val).comp (orbitLambda m d)) := by
  have hp : 0 < m := by omega
  have hn : ∀ᶠ i in atTop, δ m (η i) ≠ 0 := by
    refine Eventually.of_forall (fun i => div_ne_zero ?_ (sinh_right (hη i)))
    exact sinh_right (v:=m*η i) (by have := hη i;simp;positivity)
  obtain ⟨φ,a,Q,T,hφ,ha,hQ,hT,h⟩ := at_angle hm hd he hn
    (Converges.const _) (fun i => equation (hη i) hp hr y (x i))
  obtain ⟨k,hr',hk,R,f,hR,hD,ho,hf,hf',ht,v,ha',hQ',hT'⟩ :=
    Chart.invert_center hm hd (Nat.sub_add_cancel hr) h
  have hdeg : R.natDegree+k*m = n := by omega
  have had := hs.2.2 k R f hR hdeg hf hf' ht
  have hc : centerPolynomial v.val = f :=
    (Limit.center_eq le_rfl _ v).trans (Dimension.low_eq hf hf')
  have hcop : IsCoprime (first v.val) (second ordinary v.val) := by
    have hq := had.1
    rw [←hc] at hq
    apply Dimension.coprime_of_rhs (d:=1) (a:=Auxiliary.scalar v.val)
    simpa [rhs,centerPolynomial,sub_eq_add_neg] using hq
  refine ⟨φ,k,R,f,v,hφ,hr',hk,hR,hD,ho,hf,hf',had,hc,hcop,?_,?_,?_⟩
  · rw [ha'];exact ha
  · rw [hQ'];exact hQ
  · rw [hT'];exact hT

end XXZ.Step61.Nearby

