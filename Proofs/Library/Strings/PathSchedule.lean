import StringsIX.PathUniform
import StringsIX.XiGibbs
import AnnalsGibbs.FuseVIIGibbs

/-! Use a fixed finite sample space at each L even when the chosen
particle number varies along the path. Only the current sector
carries mass. The estimates below therefore concern the conditional
Gibbs law, without a comparison of probabilities of distinct sectors. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Inversion Filter Finset
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open scoped Topology Classical
set_option maxHeartbeats 1550000

abbrev Index (L : ℕ) := Σ k : Fin (L+1), Sector L k

structure Schedule (T : Type) where
  m : T → (L : ℕ) → Fin (L+1)
  interior : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L in atTop, ∀ t,
    ε*L ≤ ((m t L).val:ℝ) ∧ ((m t L).val:ℝ) ≤ (1-ε)*L
  coupling : T → ℝ
  compact : IsCompact (Set.range coupling)

namespace Schedule
variable {T : Type} (d : Schedule T) (E : ∀ L, Index L → ℝ)
  (F : ∀ L, Index L → ℂ)

def sector (u : ℕ → T) (L : ℕ) := (d.m (u L) L).val
theorem le (u : ℕ → T) (L : ℕ) : d.sector u L ≤ L := Nat.le_of_lt_succ (d.m (u L) L).isLt

theorem inside (u : ℕ → T) : Bond.Interior (d.sector u) := by
  obtain ⟨ε,hε,h⟩ := d.interior
  exact ⟨ε,hε,h.mono fun L hl => hl (u L)⟩

def value (t : T) (L : ℕ) (i : Sector L (d.m t L)) := E L ⟨d.m t L,i⟩

def label (t : T) (L : ℕ) (i : Sector L (d.m t L)) : Index L := ⟨d.m t L,i⟩

def prob (t : T) (L : ℕ) (i : Sector L (d.m t L)) :=
  boltzmann (fun j => -d.coupling t * d.value E t L j) i

def weights (t : T) : Prob.Weights Index where
  p L i := ∑ j, if i = d.label t L j then d.prob E t L j else 0
  pos L i := sum_nonneg fun j _ => by split <;> first | exact boltzmann_nonneg _ _ | exact le_rfl
  total := Eventually.of_forall fun L => by
    let : Nonempty (Sector L (d.m t L)) :=
      sector_index_nonempty (Nat.le_of_lt_succ (d.m t L).isLt)
    rw [sum_comm]
    simp only [sum_ite_eq',mem_univ,ite_true]
    exact sum_boltzmann _

theorem push (t : T) (L : ℕ) (g : Index L → ℝ) :
    ∑ i, (d.weights E t).p L i * g i = ∑ j, d.prob E t L j * g (d.label t L j) := by
  simp only [weights,Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem expectation (t : T) (L : ℕ) :
    ∑ i, (d.weights E t).p L i * ‖F L i‖ =
      mean_error (d.value E) (fun t L j => F L (d.label t L j)) (d.coupling t) t L :=
  d.push E t L (fun i => ‖F L i‖)

theorem markov {ι : ℕ → Type} [∀ L, Fintype (ι L)] (w : Prob.Weights ι)
    (f : ∀ L, ι L → ℂ) {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ᶠ L : ℕ in atTop, ∑ i, w.p L i * ‖f L i‖ ≤ Real.exp (-γ*L)) :
    ∀ᶠ y in Prob.large w, ‖f y.1 y.2‖ ≤ Real.exp (-(γ/2)*y.1) := by
  rw [Prob.eventually_iff]
  let S := {y : Sigma ι | ‖f y.1 y.2‖ ≤ Real.exp (-(γ/2)*y.1)}
  have ht := Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
    (neg_lt_zero.mpr (half_pos hγ)) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine squeeze_zero' (Eventually.of_forall (Prob.pos w S)) ?_ ht
  filter_upwards [h] with L hL
  let δ := Real.exp (-(γ/2)*L)
  change Prob.fail w S L ≤ δ
  apply le_of_mul_le_mul_right _ (show 0 < δ from Real.exp_pos _)
  have he : δ * δ = Real.exp (-γ*L) := by unfold δ; rw [← Real.exp_add]; congr 1; ring
  rw [he]
  refine le_trans ?_ hL
  rw [Prob.fail,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  split
  · rw [zero_mul]; exact mul_nonneg (w.pos _ _) (norm_nonneg _)
  next hi => exact mul_le_mul_of_nonneg_left (le_of_not_ge hi) (w.pos _ _)

variable [Nonempty T]

theorem control {C : ℝ}
    (he : ∀ᶠ L : ℕ in atTop, ∀ i, |E L i| ≤ C*L)
    (h : ∀ b : ℝ, ∀ u : ℕ → T, ∃ (G : ∀ L, Sector L (d.sector u L) → ℂ → ℂ)
      (U : Set ℂ) (v : ℂ) (γ : ℝ), v ∈ U ∧
        Control (fun L => boltzmann (fun j => -b * d.value E (u L) L j)) G U γ ∧
        ∀ L j, G L j v = F L (d.label (u L) L j)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ t, ∀ᶠ y in Prob.large (d.weights E t),
      ‖F y.1 y.2‖ ≤ Real.exp (-γ*y.1) := by
  have hc (b : ℝ) (u : ℕ → T) : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ L : ℕ in atTop,
      mean_error (d.value E) (fun t L j => F L (d.label t L j)) b (u L) L ≤
        Real.exp (-γ*L) := by
    obtain ⟨G,U,v,γ,hv,⟨hg,⟨A,hA⟩,_⟩,hf⟩ := h b u
    refine ⟨γ/2,half_pos hg,shrink_rate (A:=A) hg ?_⟩
    filter_upwards [hA] with L hL
    refine le_trans ?_ (hL v hv)
    unfold mean_error
    refine sum_le_sum fun i _ => ?_
    exact le_of_eq (congrArg (fun z => boltzmann (fun j => -b * d.value E (u L) L j) i * ‖z‖)
      (hf L i).symm)
  obtain ⟨γ,hγ,hg⟩ := uniform_coupling (d.value E) (fun t L j => F L (d.label t L j))
    (C:=C) d.coupling d.compact (he.mono fun L hl t i => hl (d.label t L i)) hc
  refine ⟨γ/2,half_pos hγ,fun t => markov _ _ hγ ?_⟩
  filter_upwards [hg] with L hL
  rw [d.expectation E F]
  exact hL t

#print axioms XXZ.StringsIX.Segment.Plane.Schedule.weights
#print axioms XXZ.StringsIX.Segment.Plane.Schedule.control
end Schedule
end XXZ.StringsIX.Segment.Plane
end
