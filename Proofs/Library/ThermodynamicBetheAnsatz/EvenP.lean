import AnnalsGibbs.ClaudeTBABareE

/-!
The solutions of (4.22) are even in x, for finite and for infinite tables: the reflected functions solve the same equations,
and the solutions are unique.  This is the easy-plane counterpart of the evenness in Lemma 4.1.  For open ends Theorem A(ii)
and Corollary 1.2 use it in the form ∫ρ_j = 2∫_{x>0} ρ_j.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Plane
variable {α : ℝ} {N : ℕ∞}

theorem conv_neg {k : ℝ → ℝ} (hk : ∀ x, k (-x) = k x) (f : ℝ → ℝ) (x : ℝ) :
    conv k (fun y => f (-y)) x = conv k f (-x) := by
  unfold conv
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change k (x - -y) * f (- -y) = k (-x - y) * f y
  rw [neg_neg, ← hk (-x - y)]
  congr 2
  ring

theorem KP_neg (h : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : KP α N (fun i y => h i (-y)) j x = KP α N h j (-x) := by
  unfold KP
  rw [conv_neg (sP_neg _), conv_neg (sP_neg _), conv_neg (dP_neg _ _)]

theorem KPt_neg (h : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : KPt α N (fun i y => h i (-y)) j x = KPt α N h j (-x) := by
  unfold KPt
  rw [KP_neg fun i y => (row α i).σ * h i y]

/-- The potentials are even. -/
theorem lE_even (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    lE α b z j (-x) = lE α b z j x := by
  have S := planeSol hL.pos hL.le_half b z
  rw [← hL.eq_len] at S
  have hnl : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → ∀ x, lE α b z i x =
      (if i = 1 then 4 * π * b * Real.sin (π * α) * sP α x else 0) + KP α N (fun k y => hP α z k (lE α b z k y)) i x :=
    fun i h3 h4 x => S.nl i h3 h4 x
  have hnl' : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → ∀ x, lE α b z i (-x) =
      (if i = 1 then 4 * π * b * Real.sin (π * α) * sP α x else 0) + KP α N (fun k y => hP α z k (lE α b z k (-y))) i x :=
    fun i h3 h4 x => by
      rw [KP_neg fun k y => hP α z k (lE α b z k y), hnl i h3 h4 (-x), sP_neg]
  induction N using ENat.recTopCoe with
  | top =>
    have hc : Continuous fun x => lE α b z j (-x) := (map_continuous (lE α b z j)).comp continuous_neg
    refine congrFun ((Continuous.ae_eq_iff_eq volume hc (map_continuous _)).1 ?_) x
    refine unique_nl_inf hL (l := fun i x => lE α b z i (-x)) (C := 4 * π * Real.sin (π * α) * |b| * max 1 (1 / (2*π*α)))
      (fun i _ => ((map_continuous (lE α b z i)).comp continuous_neg).aestronglyMeasurable)
      (fun i h3 => Eventually.of_forall fun x => ?_) (fun i h3 => Eventually.of_forall fun x => hnl' i h3 le_top x) h1
    rw [lE_apply, add_sub_cancel_left]
    exact (BInt.abs_le_norm (dev α b z i) _).trans (dev_norm hL.pos hL.le_half b z i)
  | coe J =>
    have h3 : j ≤ J := by exact_mod_cast h2
    exact nl_unique hL.complete (c := 4 * π * b * Real.sin (π * α))
      (L := fun i => (lE α b z i).compContinuous ⟨Neg.neg, continuous_neg⟩) (L' := fun i => lE α b z i)
      (fun i h4 h5 x => hnl' i h4 (by exact_mod_cast h5) x) (fun i h4 h5 x => hnl i h4 (by exact_mod_cast h5) x) h1 h3 x

theorem thE_even (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    thE N α b z j (-x) = thE N α b z j x := by
  unfold thE
  rw [lE_even hL b z h1 h2]

/-- The reflected equilibrium densities form a competitor. -/
theorem eqComp_neg (hL : IsLen α N) (b z : ℝ) : Competitor α N (fun j x => TE α b z j (-x)) (fun j x => rhoE N α b z j (-x))
    fun x => tauE N α b z (-x) where
  int_T j h1 h2 := ((eqComp hL b z).int_T j h1 h2).comp_neg
  int_ρ j h1 h2 := ((eqComp hL b z).int_ρ j h1 h2).comp_neg
  int_τ j h := ((eqComp hL b z).int_τ j h).comp_neg
  ρ_mem j h1 h2 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae ((eqComp hL b z).ρ_mem j h1 h2)
  τ_mem j h := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae ((eqComp hL b z).τ_mem j h)
  eq j h1 h2 := by
    filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae ((eqComp hL b z).eq j h1 h2)] with x hx
    rw [hx, sP_neg, ← KPt_neg]
    rfl

/-- The total densities are even. -/
theorem TE_even (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    TE α b z j (-x) = TE α b z j x := by
  have hc : Continuous fun x => TE α b z j (-x) := (map_continuous (tot α b z j).fn).comp continuous_neg
  refine congrFun ((Continuous.ae_eq_iff_eq volume hc (map_continuous (tot α b z j).fn)).1 ?_) x
  refine (eqComp_neg hL b z).densities hL b z (fun i h3 h4 => Eventually.of_forall fun x => ⟨?_, fun h => ?_⟩) h1 h2
  · change (tot α b z i).fn (-x) * thE N α b z i (-x) = (tot α b z i).fn (-x) * thE N α b z i x
    rw [thE_even hL b z h3 h4]
  · subst h
    change (tot α b z i).fn (-x) * thm α z i (lE α b z i (-x)) = (tot α b z i).fn (-x) * thm α z i (lE α b z i x)
    rw [lE_even hL b z h3 h4]

/-- The densities of the ordinary species and of the species + of the terminal row are even. -/
theorem rhoE_even (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    rhoE N α b z j (-x) = rhoE N α b z j x := by
  change TE α b z j (-x) * thE N α b z j (-x) = TE α b z j x * thE N α b z j x
  rw [TE_even hL b z h1 h2, thE_even hL b z h1 h2]

/-- The density of the species - of the terminal row is even. -/
theorem tauE_even {J : ℕ} (hL : IsLen α J) (b z x : ℝ) : tauE J α b z (-x) = tauE J α b z x := by
  have h1 := hL.complete.one_le
  change TE α b z J (-x) * thm α z J (lE α b z J (-x)) = TE α b z J x * thm α z J (lE α b z J x)
  rw [TE_even hL b z h1 le_rfl, lE_even hL b z h1 le_rfl]

/-- The densities of all species are even. -/
theorem spd_even (hL : IsLen α N) (b z : ℝ) (i : Sp N) (x : ℝ) :
    spd (rhoE N α b z) (tauE N α b z) i.1 (-x) = spd (rhoE N α b z) (tauE N α b z) i.1 x := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | U j => exact rhoE_even hL b z hi.1 hi.2 x
  | V j =>
    have hj : (j:ℕ∞) = N := hi.2
    subst hj
    exact tauE_even hL b z x

end XXZ.AnnalsGibbs.TBA.Plane
end
