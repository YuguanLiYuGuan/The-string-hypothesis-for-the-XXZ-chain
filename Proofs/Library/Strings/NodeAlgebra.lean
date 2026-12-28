import StringsIX.NodeLaw

/-! eq:Nav as an estimate of conditional first moments. We do not require
uniform smallness on *all* eigenlines or any nonvanishing of A or B.
Only p and C/h are used as bounded multipliers. -/
noncomputable section
namespace XXZ.StringsIX.Prob
open Filter Finset
open scoped Topology
set_option maxHeartbeats 1700000
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] {w : Weights ι}
    {p u c e d N : ∀ L, ι L → ℂ} {x : ℕ → ℂ} {m : ℕ → ℂ}
    {Y Z U j : ℂ}

def nav (m Y Z U j : ℂ) := m*Y + Z - (1+m)*j/2 + U

theorem convergence_N
    (hp : Vanishing w (fun L i => p L i - 1)) (hc : Vanishing w c)
    (he : Vanishing w e)
    (hu : Vanishing w (fun L i => u L i - U))
    (hd : Vanishing w (fun L i => d L i - (m L*Y+Z)))
    (hx : Vanishing w (fun L _ => x L))
    (bp : ∃ K, ∀ᶠ L in atTop, ∀ i, ‖p L i‖ ≤ K)
    (bc : ∃ K, ∀ᶠ L in atTop, ∀ i, ‖c L i‖ ≤ K)
    (bm : ∃ K, ∀ᶠ L in atTop, ‖m L‖ ≤ K)
    (hne : ∀ᶠ L in atTop, ∀ i, N L i = p L i *
       (d L i - (1+m L)*j/2 - x L - e L i) + u L i*(1+c L i)) :
    Vanishing w (fun L i => N L i - nav (m L) Y Z U j) := by
  obtain ⟨P,hP⟩ := bp
  obtain ⟨C,hC⟩ := bc
  obtain ⟨M,hM⟩ := bm
  have hmp := hp.mul (B:=fun L _ => m L) (C:=M) (hM.mono fun _ h _ => h)
  have h₁ := ((hd.sub hx).sub he).mul hP
  have h₂ := (hmp.left (Y-j/2)).add (hp.left (Z-j/2))
  have h₃ := (hu.add (hu.mul hC)).add (hc.left U)
  refine ((h₁.add h₂).add h₃).congr ?_
  filter_upwards [hne] with L hL i
  rw [hL,nav]
  ring

theorem sum_at_free
    (h : Vanishing w (fun _ _ => -nav 1 Y Z U j)) : Y + Z = j-U := by
  have hn : Tendsto (fun _ : ℕ => ‖-nav 1 Y Z U j‖) atTop (𝓝 0) := by
    apply Tendsto.congr' _ h
    filter_upwards [w.total] with n ht
    simp only [←sum_mul,ht,one_mul]
  have he := tendsto_nhds_unique tendsto_const_nhds hn
  rw [norm_eq_zero,neg_eq_zero,nav] at he
  linear_combination he

theorem nav_target (h : Y + Z = j-U) (m : ℂ) :
    nav m Y Z U j = (1-m)*((U+Z-Y)/2) := by
  unfold nav
  linear_combination (1+m)/2*h

#print axioms convergence_N
#print axioms sum_at_free
#print axioms nav_target
end XXZ.StringsIX.Prob
end
