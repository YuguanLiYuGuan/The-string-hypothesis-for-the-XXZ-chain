import XXZ.PhaseFourSiteMetric

/-! Resolve §4. The permutation and sign change matrices of
PhaseThreeFreeReflection, now jointly analytic in η and the shifts.
The proof of regularity uses the entries of FcPermuteCycle.checkedR_analyticAt. -/
noncomputable section
open Matrix Complex Filter Equiv
open scoped Topology ComplexConjugate Matrix.Norms.Operator
namespace XXZ.Step61.Site.Moving
open Bethe Step60.Free.Reflection
variable {L : ℕ} {η : ℂ}

theorem checked (M : ℕ) (j k : Fin L) (he : sinh η ≠ 0)
    {v : Shifts L → ℂ} (hv : AnalyticAt ℂ v 0) (h₀ : v 0 = 0) :
    AnalyticAt ℂ (fun p : ℂ × Shifts L => checkedR M j k p.1 (v p.2)) (η,0) := by
  let F := fun p : ℂ × Shifts L => checkedR M j k p.1 (v p.2)
  have hf : F = ∑ i, ∑ l, fun p => F p i l • Matrix.single i l (1 : ℂ) := by
    funext p
    simp only [Finset.sum_apply,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  change AnalyticAt ℂ F _
  rw [hf]
  refine Finset.univ.analyticAt_sum fun i _ => Finset.univ.analyticAt_sum fun l _ =>
    AnalyticAt.smul (f:=fun p => F p i l) ?_ analyticAt_const
  have ht : AnalyticAt ℂ (fun p : ℂ × Shifts L => v p.2) (η,0) :=
    hv.comp (f:=Prod.snd) analyticAt_snd
  have ha : AnalyticAt ℂ (fun p : ℂ × Shifts L => sinh (v p.2 + p.1) / sinh p.1) (η,0) :=
    (analyticAt_sinh.comp (ht.add analyticAt_fst)).div (analyticAt_sinh.comp analyticAt_fst) he
  have hb : AnalyticAt ℂ (fun p : ℂ × Shifts L => sinh (v p.2) / sinh p.1) (η,0) :=
    (analyticAt_sinh.comp ht).div (analyticAt_sinh.comp analyticAt_fst) he
  have hn : sinh (v 0 + η) / sinh η ≠ 0 := by simp [h₀,he]
  simp only [F,checkedR,Matrix.smul_apply,smul_eq_mul,sectorPart,rawChecked_entry]
  apply (ha.inv hn).mul
  by_cases h : sectorBits i j = sectorBits i k
  · simp only [ite_eq_left h]
    exact ha.mul analyticAt_const
  simp only [ite_eq_right h]
  exact (hb.mul analyticAt_const).add analyticAt_const

def Intertwines (M : ℕ) (η : ℂ) (d e : Shifts L → Shifts L) :=
  ∃ U : ℂ × Shifts L → Matrix (Sector L M) (Sector L M) ℂ,
    AnalyticAt ℂ U (η,0) ∧ U (η,0) = 1 ∧
    ∀ z, sinh z ≠ 0 → ∀ x u, inhomogeneousSectorTransfer L M z (e x) u * U (z,x) =
      U (z,x) * inhomogeneousSectorTransfer L M z (d x) u

theorem Intertwines.trans {M : ℕ} {d e f : Shifts L → Shifts L}
    (h : Intertwines M η d e) (h' : Intertwines M η e f) : Intertwines M η d f := by
  obtain ⟨U,hU,h₀,he⟩ := h
  obtain ⟨V,hV,h₁,hf⟩ := h'
  refine ⟨fun p => V p * U p,hV.mul hU,by simp [h₀,h₁],fun z hz x u => ?_⟩
  rw [←Matrix.mul_assoc,hf z hz,Matrix.mul_assoc,he z hz,Matrix.mul_assoc]
theorem permute (M : ℕ) (he : sinh η ≠ 0)
    (p : Equiv.Perm (Fin L)) (d : Shifts L → Shifts L)
    (hd : AnalyticAt ℂ d 0) (h0 : d 0 = 0) : Intertwines M η d (fun x => d x ∘ p) := by
  cases L with
  | zero =>
    refine ⟨fun _ => 1,analyticAt_const,rfl,fun z _ x u => ?_⟩
    simp only [show d x ∘ p = d x from funext fun j => Fin.elim0 j,Matrix.mul_one,Matrix.one_mul]
  | succ n =>
    have hp : p ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hp using Submonoid.closure_induction generalizing d with
    | one => exact ⟨fun _ => 1,analyticAt_const,rfl,fun _ _ _ _ => by simp⟩
    | mul a b _ _ ha hb =>
      have hc : AnalyticAt ℂ (fun x => d x ∘ a) 0 :=
        analyticAt_pi_iff.mpr (fun i => analyticAt_pi_iff.mp hd _)
      exact (ha d hd h0).trans (hb _ hc (by rw [h0];rfl))
    | mem p hp =>
      obtain ⟨i,rfl⟩ := hp
      let v := fun x => d x i.succ - d x i.castSucc
      have hv : AnalyticAt ℂ v 0 :=
        (analyticAt_pi_iff.mp hd _).sub (analyticAt_pi_iff.mp hd _)
      have hz : v 0 = 0 := by simp [v,h0]
      exact ⟨fun p => checkedR M i.castSucc i.succ p.1 (v p.2),checked M _ _ he hv hz,
        by simp only [hz,checkedR_zero _ _ _ he],
        fun z h x u => inhomogeneousSectorTransfer_adjacent M (j:=i.castSucc) (k:=i.succ)
          rfl h (d x) u⟩

theorem sign (M : ℕ) (he : sinh η ≠ 0) (d : Shifts L → Shifts L)
    (hd : AnalyticAt ℂ d 0) (h0 : d 0 = 0) (j : Fin L) :
    Intertwines M η d (fun x => Function.update (d x) j (-d x j)) := by
  cases L with
  | zero => exact Fin.elim0 j
  | succ n =>
    let p := Equiv.swap (Fin.last n) j
    let e := fun x => Function.update (d x) j (-d x j)
    have hp : p (Fin.last n) = j := Equiv.swap_apply_left _ _
    have hh (x) : e x ∘ p = Function.update (d x ∘ p) (Fin.last n) (-(d x ∘ p) (Fin.last n)) := by
      funext i
      by_cases hi : i = Fin.last n
      · simp [e,hi,hp]
      have h' : p i ≠ j := by rw [← hp]; exact p.injective.ne hi
      simp [Function.update_of_ne hi,e,Function.update_of_ne h']
    have hc : AnalyticAt ℂ (fun x => e x ∘ p) 0 := by
      apply analyticAt_pi_iff.mpr
      intro i
      by_cases h : p i = j
      · simp only [Function.comp_apply,h,e,Function.update_self]
        exact (analyticAt_pi_iff.mp hd j).neg
      simp only [Function.comp_apply,e,Function.update_of_ne h]
      exact analyticAt_pi_iff.mp hd _
    have hz : e 0 ∘ p = 0 := by
      simp [hh,h0]
    have hmid : Intertwines M η (fun x => d x ∘ p) (fun x => e x ∘ p) := by
      refine ⟨fun _ => 1,analyticAt_const,rfl,fun z _ x u => ?_⟩
      simp only [hh,inhomogeneousSectorTransfer_last_sign M (Fin.last n) rfl,Matrix.mul_one,Matrix.one_mul]
    have h := ((permute M he p d hd h0).trans hmid).trans (permute M he p _ hc hz)
    have heq : (fun x => (e x ∘ p) ∘ p) = e :=
      funext fun x => funext fun i => congrArg (e x) (Equiv.swap_apply_self _ _ i)
    rw [heq] at h
    exact h

theorem negate (L M : ℕ) (he : sinh η ≠ 0) :
    Intertwines M η (L:=L) id (fun x => -x) := by
  let d := fun (s : Finset (Fin L)) (x : Shifts L) (j : Fin L) => if j ∈ s then -x j else x j
  have hd (s) : Intertwines M η id (d s) := by
    induction s using Finset.induction_on with
    | empty =>
      have h : d ∅ = id := by funext x j; simp [d]
      rw [h]
      exact ⟨fun _ => 1,analyticAt_const,rfl,fun _ _ _ _ => by simp⟩
    | @insert i s hi ih =>
      have hc : AnalyticAt ℂ (d s) 0 := by
        apply analyticAt_pi_iff.mpr
        intro j
        by_cases hj : j ∈ s <;> simp only [hj,ite_true,ite_false]
        · exact (analyticAt_pi_iff.mp (show AnalyticAt ℂ (id : Shifts L → Shifts L) 0 from analyticAt_id) j).neg
        exact (analyticAt_pi_iff.mp (show AnalyticAt ℂ (id : Shifts L → Shifts L) 0 from analyticAt_id) j)
      have h : d (insert i s) = fun x => Function.update (d s x) i (-d s x i) := by
        funext x j
        by_cases hj : j = i
        · simp [d,hj,hi]
        simp [d,hj]
      rw [h]
      exact ih.trans (sign M he _ hc (by funext j; simp [d]) i)
  have h : d Finset.univ = fun x => -x := by funext x j; simp [d]
  rw [←h]
  exact hd _



theorem uniform (L M : ℕ) (he : sinh η ≠ 0) :
    ∀ᶠ θ in 𝓝 (0 : Shifts L), Imaginary θ →
      ∃ A : ℂ → Matrix (Sector L M) (Sector L M) ℂ, ContinuousAt A η ∧ Separates (A η) ∧
      ∀ᶠ z in 𝓝 η, Separates (A z) ∧ (conj z = -z → ∀ u, conj u = -u →
        A z * inhomogeneousSectorTransfer L M z θ u =
        (inhomogeneousSectorTransfer L M z θ u)ᴴ * A z) := by
  obtain ⟨U,hU,h₀,hu⟩ := negate L M he
  have h1 : ∀ᶠ p in 𝓝 (η,(0 : Shifts L)), Separates (U p) :=
    hU.continuousAt.tendsto.eventually (h₀.symm ▸ near_identity)
  have ht : Tendsto (fun θ : Shifts L => (η,θ)) (𝓝 0) (𝓝 (η,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually hU.eventually_analyticAt,ht.eventually
    (eventually_eventually_nhds.mpr h1)] with θ ha hb hθ
  have ht' : Tendsto (fun z => (z,θ)) (𝓝 η) (𝓝 (η,θ)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨fun z => U (z,θ),ha.continuousAt.tendsto.comp ht',hb.self_of_nhds,?_⟩
  filter_upwards [ht'.eventually hb,continuous_sinh.continuousAt.eventually_ne he] with z h hz
  refine ⟨h,fun hc u hu' => ?_⟩
  rw [transfer_adjoint,hc,hu',neg_neg,neg_neg,show (fun j => conj (θ j)) = -θ from funext hθ]
  exact (hu z hz θ u).symm

end XXZ.Step61.Site.Moving

end

