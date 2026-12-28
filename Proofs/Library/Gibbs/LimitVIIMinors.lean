import AnnalsGibbs.LimitVIIWeights

/-! Every maximal minor vanishes before restricting to a joint line.
Scaling the spectral variable and the individual columns preserves this
identity. At zero use continuity of the normalized entries. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
set_option maxHeartbeats 850000
variable {L M : ℕ} {l : List (Fin L)}

variable {J N : Type} [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def Vanish (A : ℂ → J → Matrix N N ℂ) : Prop := ∀ r, minorOperator A r = 0

theorem vanish_of_generic {E : X → Equation J} {H : X → ℂ → Matrix N N ℂ} {x : X}
    (hf : ∀ t, AnalyticFactors (K := ℂ) E t)
    (ha : ∀ t u i j, AnalyticAt ℂ (fun z => H z u i j) t)
    (h : ∀ᶠ t in 𝓝 x, BetheBasis (E t) (H t)) (y : X) :
    Vanish ((E y).operators (H y)) := by
  intro r
  ext i j
  have hA : AnalyticOnNhd ℂ (fun t => minorOperator ((E t).operators (H t)) r i j) Set.univ :=
    fun t _ => analytic_minor (A := fun z => (E z).operators (H z))
      (analytic_operators (hf t) (ha t)) r i j
  apply hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ x) _ (Set.mem_univ y)
  filter_upwards [h] with t ht
  rw [complete_minor_zero (complete_of_BetheBasis ht)]
  rfl

omit [Fintype J] [DecidableEq J] in
theorem scale_prod (B : J → Matrix N N ℂ) (k : J → ℂ) (l : List J) :
    (l.map fun j => k j • B j).prod = (l.map k).prod • (l.map B).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons,List.prod_cons,ih,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm _ (k j)]

theorem Vanish.scale {A B : ℂ → J → Matrix N N ℂ} (h : Vanish A)
    (z : ℂ) (k : J → ℂ) (he : ∀ u j, B u j = k j • A (z*u) j) :
    Vanish B := by
  intro r
  have hs := congrArg (fun Y : Matrix N N ℂ => (Finset.univ.toList.map k).prod • Y)
    (h (fun j => z * r j))
  refine Eq.trans ?_ (hs.trans (smul_zero _))
  simp only [minorOperator,he,scale_prod,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem continue_vanish {E : ℂ → Equation J} {H : ℂ → ℂ → Matrix N N ℂ}
    (hf : ∀ t, AnalyticFactors (K := ℂ) E t)
    (ha : ∀ t u i j, AnalyticAt ℂ (fun z => H z u i j) t)
    (h : ∀ t, t ≠ 0 → Vanish ((E t).operators (H t))) (z : ℂ) :
    Vanish ((E z).operators (H z)) := by
  by_cases hz : z = 0
  · subst z
    intro r
    ext i j
    have ht := (analytic_minor (A := fun t => (E t).operators (H t))
      (analytic_operators (hf 0) (ha 0)) r i j).continuousAt.tendsto
    refine tendsto_nhds_unique_of_eventuallyEq (ht.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))
      (tendsto_const_nhds (x := (0 : Matrix N N ℂ) i j)) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [h y hy r]
  exact h z hz

theorem Vanish.restrict {D : Equation J} {H : ℂ → Matrix N N ℂ} {τ : ℂ → ℂ} {v : N → ℂ}
    (h : Vanish (D.operators H)) (hne : v ≠ 0) (hv : ∀ u, H u *ᵥ v = τ u • v) :
    MinorsVanish (D.withEigenvalue τ).rows := by
  intro r
  have ha := minor_action (operators_joint (D := D) hv) r
  rw [h r,zero_mulVec] at ha
  exact (smul_eq_zero.mp ha.symm).resolve_right hne

theorem per_hyperbolic (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (η w : ℂ) :
    Vanish ((equation M η (0 : Fin L → ℂ) w).operators (transfer M l η 0 w)) := by
  obtain ⟨x,hx⟩ := common_open M hl hall
  exact vanish_of_generic (parameters_analytic M) (matrix_analytic l) hx (η,0,w)

theorem op_hyperbolic (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (η p q : ℂ) :
    Vanish ((Open.equation M η (0 : Fin L → ℂ) p q).operators (Open.cleared M l η 0 p q)) := by
  obtain ⟨x,hx⟩ := Open.common_open M hl hall
  exact vanish_of_generic (Open.parameters_analytic M) (Open.matrix_analytic l) hx (η,0,p,q)

#print axioms vanish_of_generic
#print axioms scale_prod
#print axioms Vanish.scale
#print axioms continue_vanish
#print axioms Vanish.restrict
#print axioms per_hyperbolic
#print axioms op_hyperbolic
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
end
