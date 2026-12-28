import AFCBulk
import FnEndCluster
import Bridge.CluMean

/-! Proposition 3.2 (iv). The bulk functional is unital and positive on every
local matrix algebra. Extending a local operator by identities on either side
does not change its bulk expectation. -/
noncomputable section
open Filter
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.AFC
open Original Original.Insertion Original.Insertion.Ends Product Step61.Site.Fusion.Spin.Pass
open Gibbs Gibbs.Bond

variable {d e L p j : ℕ} {b z Δ : ℝ}

theorem place_nested (X : Physical d) (hp : p+e ≤ L) (hj : j+d ≤ e) :
    place L p (place e j X) = place L (p+j) X := by
  have hpart (x : Bits L) : part d (part e x p) j = part d x (p+j) := by
    funext i
    unfold part
    rw [extend, dite_eq_left (show j+i.val < e by omega)]
    simp [add_assoc]
  ext y x
  let O := ∀ i : Fin L, i.val < p ∨ p+e ≤ i.val → x i = y i
  let I := ∀ i : Fin e, i.val < j ∨ j+d ≤ i.val → part e x p i = part e y p i
  let T := ∀ i : Fin L, i.val < p+j ∨ p+j+d ≤ i.val → x i = y i
  have hsub (u : Bits L) (i : Fin e) :
      part e u p i = u ⟨p+i.val, by omega⟩ := by
    rw [part,extend,dite_eq_left (show p+i.val < L by omega)]
  have ht : T ↔ O ∧ I := by
    constructor
    · intro h
      refine ⟨fun i hi => h i (by omega), ?_⟩
      intro i hi
      rw [hsub,hsub]
      exact h _ (by dsimp; omega)
    · rintro ⟨ho,hi⟩ i h
      by_cases he : i.val < p ∨ p+e ≤ i.val
      · exact ho i he
      let k : Fin e := ⟨i.val-p, by omega⟩
      have hh := hi k (by dsimp [k]; omega)
      rw [hsub,hsub,show (⟨p+k.val,by omega⟩ : Fin L) = i by
        apply Fin.ext; dsimp [k]; omega] at hh
      exact hh
  simp only [place,Matrix.of_apply,hpart]
  change (if O then if I then _ else 0 else 0) = if T then _ else 0
  by_cases ho : O <;> simp [ht,ho]

theorem place_pos {X : Physical d} (hX : 0 ≤ X) (hp : p+d ≤ L) :
    0 ≤ place L p X := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [place_insertAt, insertAt]
  exact join_pos _ (join_pos _ zero_le_one hX) zero_le_one

theorem mean_place_pos {X : Physical d} (hX : 0 ≤ X) (hp : p+d ≤ L) :
    0 ≤ Insertion.mean b z Δ (place L p X) := by
  have h := place_pos hX hp
  rw [mean_state, Clu.mean_real (free_self b z Δ _) h.isSelfAdjoint]
  exact Complex.nonneg_iff.mpr ⟨Clu.mean_pos (free_self b z Δ _) h, rfl⟩

/-- Normalization, complex linearity, positivity, and restriction to every
subinterval. Both outer margins of the subinterval are arbitrary. -/
def LocalState (a : (d : ℕ) → Physical d → ℂ) : Prop :=
  ∀ d : ℕ, 0 < d →
    a d 1 = 1 ∧ (∀ X Y : Physical d, a d (X+Y) = a d X + a d Y) ∧
    (∀ (c : ℂ) (X : Physical d), a d (c • X) = c * a d X) ∧
    (∀ X : Physical d, 0 ≤ X → 0 ≤ a d X) ∧
    (∀ (e j : ℕ) (X : Physical d), j+d ≤ e → a e (place e j X) = a d X)

theorem state_of_limits {a : (d : ℕ) → Physical d → ℂ}
    (h : ∀ d, 0 < d → ∀ X : Physical d,
      Tendsto (fun r : ℕ × ℕ => spinOne b z Δ r.1 r.2 X) atTop (𝓝 (a d X))) :
    LocalState a := by
  intro d hd
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine tendsto_nhds_unique (h d hd 1) (tendsto_const_nhds.congr ?_)
    intro r
    rw [spinOne,← place_succ,place_one _ _ _ (by omega),mean_state,
      Clu.mean_unit (free_self b z Δ _)]
  · intro X Y
    refine tendsto_nhds_unique (h d hd _) (((h d hd X).add (h d hd Y)).congr ?_)
    intro r
    have hh (L p : ℕ) : placed L p (X+Y) = placed L p X + placed L p Y := by
      ext i j
      simp only [placed,Matrix.of_apply,Matrix.add_apply]
      split <;> simp
    simp only [spinOne,hh,mean_state,Clu.mean_add]
  · intro c X
    refine tendsto_nhds_unique (h d hd _) ((tendsto_const_nhds.mul (h d hd X)).congr ?_)
    intro r
    have hh (L p : ℕ) : placed L p (c • X) = c • placed L p X := by
      ext i j
      simp only [placed,Matrix.of_apply,Matrix.smul_apply]
      split <;> simp
    simp only [spinOne,hh,mean_state,Clu.mean_smul]
  · intro X hX
    apply ge_of_tendsto (h d hd X)
    filter_upwards with r
    rw [spinOne,← place_succ]
    exact mean_place_pos hX (by omega)
  · intro e j X hj
    let f := fun r : ℕ × ℕ => (r.1+j,r.2+(e-(j+d)))
    have hf : Tendsto f atTop atTop := by
      apply tendsto_atTop.2
      intro r
      filter_upwards [eventually_ge_atTop r] with s hs
      exact ⟨hs.1.trans (Nat.le_add_right _ _),hs.2.trans (Nat.le_add_right _ _)⟩
    refine tendsto_nhds_unique (h e (by omega) _) (((h d hd X).comp hf).congr ?_)
    intro r
    simp only [Function.comp_apply,f,spinOne,← place_succ]
    rw [place_nested X (by omega) hj,
      show r.1+j+1 = r.1+1+j by omega,
      show r.1+j+(d+1)+(r.2+(e-(j+d)))+1 = r.1+(e+1)+r.2+1 by omega]

theorem bulk_state (b z Δ : ℝ) :
    ∃ (a : Params → (d : ℕ) → Physical d → ℂ) (K γ ε : ℝ), 1 ≤ K ∧ 0 < γ ∧ 0 < ε ∧
      let U := Metric.ball ((b:ℂ),(z:ℂ)) ε
      (∀ b' z' : ℝ, ((b':ℂ),(z':ℂ)) ∈ U → LocalState (a (b',z')) ∧
        ∀ L p d : ℕ, 0 < d → p+d ≤ L → ∀ X : Physical d,
          ‖Insertion.mean b' z' Δ (place L p X) - a (b',z') d X‖ ≤
            (2*K)^(d+1)*‖X‖*Real.exp (-γ * ((min p (L-(p+d)) : ℕ):ℝ))) ∧
      ∀ d : ℕ, 0 < d → ∀ X : Physical d,
        AnalyticOnNhd ℂ (fun w => a w d X) U ∧
        ∀ w ∈ U, ‖a w d X‖ ≤ K^(d+1) * ‖X‖ ∧
          ∀ p q : ℕ, let L := p+(d+1)+q+1
          ‖pairNumerator Δ (placed L p X) w / matrixPairZ Δ L w - a w d X‖ ≤
            K^(d+1) * ‖X‖ * Real.exp (-γ*((min p q + 1 : ℕ):ℝ)) := by
  obtain ⟨t,P,u,ψ,K,γ,ε,hK,hγ,hε,_,hs,hr⟩ := gibbs_insertion_expansion b z Δ
  refine ⟨fun w _ X => physicalBulk Δ t P w X,K,γ,ε,hK,hγ,hε,?_⟩
  intro U
  refine ⟨fun b' z' hw => ⟨state_of_limits (b:=b') (z:=z') (Δ:=Δ)
    (fun d hd X => ((hr b' z' hw).1 d hd X).2.2.1), ?_⟩, ?_⟩
  · intro L p d hd hp X
    obtain ⟨_,hn,_,he⟩ := (hr b' z' hw).1 d hd X
    by_cases h : min p (L-(p+d)) = 0
    · exact touching b' z' Δ X hp h hK hn
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    let q := L-(p+1+d+1)
    have hl : L = p+(d+1)+q+1 := by unfold q; omega
    have hm : min (p+1) (L-(p+1+d)) = min p q + 1 := by omega
    rw [place_succ,hm,hl]
    refine (he p q).trans ?_
    have hK' : 0 ≤ K := by linarith
    have hk : K ≤ 2*K := by linarith
    gcongr
  intro d hd X
  refine ⟨fun w hw => ((hs w hw).single d X).2.1, ?_⟩
  intro w hw
  obtain ⟨_, _, hn, _, he⟩ := (hs w hw).single d X
  refine ⟨hn, fun p q => ?_⟩
  dsimp only
  rw [(complex_ratios (hs w hw)).2.1 p q d hd X]
  exact (he p q).2

#print axioms state_of_limits
#print axioms bulk_state
#print axioms place_nested
#print axioms mean_place_pos
end XXZ.AnnalsGibbs.TBA.Bridge.AFC
end
