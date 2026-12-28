import AnnalsGibbs.DVIIIRatDecay

/-! Continuity of rational path sums and a uniform contraction factor in a neighbourhood, following PhaseFourSiteStripConnected and CollapseStrict. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator
open Step61.Site.Fusion.Spin (EndSpace depth opposite depth_le opposite_spec spinLift lowerIndex higherIndex reflected residue residue_trace Label residue_continuous trace_continuous)
set_option maxHeartbeats 1150000
variable {M k : ℕ} {η v : ℂ} {G H : EndSpace M} {Q : EndSpace M → ℝ}

open Metric
open Step61.Site.Fusion.Spin (State)
variable {T : Type} [TopologicalSpace T]

section
variable {η v : T → ℂ} {Q : T → EndSpace M → ℝ}

theorem L_continuous {X : Type} [TopologicalSpace X] {α β : X → ℂ}
    (ha : Continuous α) (hb : Continuous β) (i j : Step61.Site.Fusion.Spin.State M) :
    Continuous (fun x => L M (α x) (β x) i j) := by
  simp only [L,Matrix.of_apply,S,p]
  exact ((hb.add (continuous_const.mul ha)).mul continuous_const).add
    ((continuous_const.mul ha).mul continuous_const)

theorem localAction_continuous (M : ℕ) (hη : Continuous η) (hv : Continuous v) (a b : Bool) :
    Continuous (fun p : T × EndSpace M => localAction (η p.1) (v p.1) p.2 a b) := by
  apply continuous_matrix
  intro i j
  simp only [localAction_apply]
  have he := hη.comp (continuous_fst (Y:=EndSpace M))
  have hw := hv.comp (continuous_fst (Y:=EndSpace M))
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (L_continuous he (hw.add he) _ _).mul (continuous_finsetSum _ fun _ _ =>
      ((continuous_apply_apply _ _).comp continuous_snd).mul
        (L_continuous he (hw.neg.sub (continuous_const.mul he)) _ _).neg)

theorem paths_joint (hη : Continuous η) (hv : Continuous v)
    (hc : Continuous (fun p : T × EndSpace M => Q p.1 p.2)) (k : ℕ) :
    Continuous (fun p : T × EndSpace M => paths (η p.1) (v p.1) (Q p.1) k p.2) := by
  induction k with
  | zero => simpa [paths_zero] using hc
  | succ k ih =>
    simp only [paths_succ]
    exact continuous_finsetSum _ fun i _ => ih.comp (continuous_fst.prodMk
      ((residue_continuous M).comp (localAction_continuous M hη hv i.1 i.2)))

end

theorem near_ratio {η v : T → ℂ} {Q : T → EndSpace M → ℝ} {s : T}
    (hη : Continuous η) (hv : Continuous v)
    (hc : Continuous (fun p : T × EndSpace M => Q p.1 p.2))
    (hQ : ∀ z (c : ℂ) (G : EndSpace M), Q z (c • G) = ‖c‖^2*Q z G)
    (hs : ∀ G : EndSpace M, G ≠ 0 → G.trace = 0 →
      paths (η s) (v s) (Q s) (3*M) G < factor M (η s) (v s) ^ (3*M) * Q s G) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ t in 𝓝 s, ∀ G : EndSpace M, G.trace=0 →
      paths (η t) (v t) (Q t) (3*M) G ≤ r*(factor M (η t) (v t) ^ (3*M)*Q t G) := by
  let S' := sphere (0:EndSpace M) 1 ∩ {G : EndSpace M | G.trace=0}
  have hk : IsCompact S' := (isCompact_sphere _ _).inter_right
    (isClosed_eq (trace_continuous M) continuous_const)
  have hf : Continuous (fun p : T × EndSpace M => factor M (η p.1) (v p.1)) := by
    unfold factor scalar S
    fun_prop
  have hp : Continuous (fun q : (T × ℝ) × EndSpace M => (q.1.1,q.2)) := by fun_prop
  have hu : ∀ᶠ p in 𝓝 (s,(1:ℝ)), ∀ G ∈ S', paths (η p.1) (v p.1) (Q p.1) (3*M) G <
      p.2 * (factor M (η p.1) (v p.1) ^ (3*M)*Q p.1 G) := by
    apply hk.eventually_forall_of_forall_eventually
    intro G hG
    have hn : G ≠ 0 := by
      have hh := hG.1
      intro e
      simp [e] at hh
    apply (isOpen_lt ((paths_joint hη hv hc (3*M)).comp hp)
      ((continuous_snd.comp continuous_fst).mul (((hf.pow (3*M)).mul hc).comp hp))).eventually_mem
    change _ < (1:ℝ) * _
    rw [one_mul]
    exact hs G hn hG.2
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hu
  have heV : ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ V := mem_nhdsWithin_of_mem_nhds hV
  have heP : ∀ᶠ r in 𝓝[<] (1:ℝ), 0 < r := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  have heL : ∀ᶠ r in 𝓝[<] (1:ℝ), r < 1 := self_mem_nhdsWithin
  obtain ⟨r,hrV,hpos,hr⟩ := (heV.and (heP.and heL)).exists
  have he : ∀ᶠ t in 𝓝 s, ∀ G ∈ S', paths (η t) (v t) (Q t) (3*M) G <
      r*(factor M (η t) (v t) ^ (3*M)*Q t G) :=
    (show ∀ᶠ t in 𝓝 s, t ∈ U from hU).mono fun t ht => hUV (a:=(t,r)) ⟨ht,hrV⟩
  refine ⟨r,hpos.le,hr,he.mono ?_⟩
  intro t ht G hG
  by_cases e : G=0
  · subst G
    have h₁ : Q t 0=0 := by simpa using hQ t 0 0
    have h₂ : paths (η t) (v t) (Q t) (3*M) 0=0 := by
      simpa using paths_smul (hQ t) (η t) (v t) (3*M) 0 0
    simp [h₁,h₂]
  let b := (‖G‖:ℂ)⁻¹
  have hg := norm_pos_iff.mpr e
  have hn : ‖b‖ = ‖G‖⁻¹ := by simp [b]
  have h₁ : b • G ∈ S' := by
    refine ⟨?_,by rw [Set.mem_ofPred_eq,trace_smul,hG,smul_zero]⟩
    rw [mem_sphere,dist_zero_right,norm_smul,hn,inv_mul_cancel₀ hg.ne']
  have h₂ := ht _ h₁
  rw [paths_smul (hQ t),hQ] at h₂
  apply le_of_mul_le_mul_left _ (show 0 < ‖b‖^2 by rw [hn];positivity)
  exact h₂.le.trans_eq (by ring)

#print axioms L_continuous
#print axioms localAction_continuous
#print axioms paths_joint
#print axioms near_ratio
end XXZ.AnnalsGibbs.Product.Rational
end