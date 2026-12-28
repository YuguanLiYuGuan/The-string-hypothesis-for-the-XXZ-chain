import XXZ.PhaseFourTrackPack
import XXZ.PhaseFourGAngleWeakFull

/-! Step 70, determinant estimate (15). No hypothesis on observations,
root windows or extraction of the omitted fraction remains. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Assignment Contour Contour.Extension Step33 Volume Volume.Slice
variable {l M C α γ : ℝ} {k : ℕ} {β : ℕ → ℝ}
  {N q b : ℕ → ℕ} {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α}
  {s : ∀ n, Step65.Physical.Data n (β n)} {E : ∀ n, Finset (Word n)} {S : CentreSets}


def missed (s : ∀ n, Step65.Physical.Data n (β n)) (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (k : ℕ) (l M : ℝ) (n : ℕ) (w : Word n) :=
  n - observedCount α k (observed s hα hi k l M n w)

theorem WindowRows.observations (h : WindowRows s hα hi l M E S)
    (hn : Tendsto N atTop atTop) (W : ∀ i, Word (N i)) (hw : ∀ i, W i ∉ E (N i)) :
    Tendsto (fun i => (observedCount α k (observed s hα hi k l M (N i) (W i)):ℝ)/N i)
      atTop (𝓝 (targetMass α k l M)) :=
  rowSum_limit (f:=fun i => observed s hα hi k l M (N i) (W i))
    (fun j _ => h.counts j N hn W (Eventually.of_forall hw))

theorem WindowRows.estimate (h : WindowRows s hα hi l M E S)
    (hm : targetMass α k l M ≤ 1) (hγ : 0 < γ) :
    ∀ᶠ n in atTop, ∀ w, w ∉ E n →
      (observedCount α k (observed s hα hi k l M n w):ℝ) + missed s hα hi k l M n w ≤
        n + γ*n := by
  by_contra! he
  choose N hN using frequently_atTop.mp he
  choose W hw he' using (fun i => (hN i).2)
  have hn : Tendsto N atTop atTop := tendsto_atTop_mono (fun i => (hN i).1) tendsto_id
  have hu := (h.observations (k:=k) hn W hw).eventually_lt_const (show targetMass α k l M <
    1+γ by linarith)
  obtain ⟨i,hlt,hn'⟩ := (hu.and (hn.eventually (eventually_gt_atTop 0))).exists
  rw [div_lt_iff₀ (show 0 < (N i:ℝ) by exact_mod_cast hn')] at hlt
  specialize he' i
  unfold missed at he'
  by_cases hle : observedCount α k (observed s hα hi k l M (N i) (W i)) ≤ N i
  · rw [Nat.cast_sub hle] at he'
    linarith [mul_pos hγ (show 0 < (N i:ℝ) by exact_mod_cast hn')]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle),Nat.cast_zero] at he'
    linarith

theorem actual_windows : FixedPhysical := by
  intro α ha hi β hβ hv ht s
  obtain ⟨c,hc,ht⟩ := ht
  let hα := unit_interval ha
  have hm := fun n => unit_interval (hv n).1
  have hi' := fun n => (hv n).2
  obtain ⟨R,hR,h1,h2⟩ := compact_interval hα
  have h₀ : R ∈ Ico (0:ℝ) 1 := ⟨by linarith,hR⟩
  have hρ := ordinaryRow_bounded hα h₀ (by linarith) h2.le
  have hC := (densityBound_pos h₀).le
  obtain ⟨A,hA,hblocks⟩ := Smooth.window hα hi hβ hc ht (omittedBound (densityBound R) + 1)
  refine ⟨discrepancy A (densityBound R),?_⟩
  intro k l M hk hl hM γ hγ
  obtain ⟨E,S,h⟩ := window_rows s hα hi hβ hm hi' hc ht hl hM
  have hr := (mass_range hα hi hC hρ hk hl hM).2
  refine ⟨missed s hα hi k l M,E,h.negligible,h.estimate hr hγ,?_⟩
  intro N hn W hw
  obtain ⟨L,hL⟩ := Smooth.bound hα hi hl M k hβ
  obtain ⟨B,F,hB,hD,hz⟩ := hblocks k l M L hl (hl.trans hM).le
  obtain ⟨φ,τ,T,c',H,v,hφ,hc',_,hτ,_,he⟩ := h.packed (W:=W) hn.tendsto_atTop
    (Eventually.of_forall hw) hβ hm hi' hc ht (fun j (_ : j < k) => hρ j) F
  have hp := (hn.comp hφ).tendsto_atTop
  obtain ⟨hr',hb⟩ := Packed.evaluate (W:=fun i => W (φ i)) hτ v hp hβ
    hC hρ hk hl hM he hA hB hD hL (hz c' hc')
  refine ⟨φ,τ,hφ,?_,?_,hb⟩
  · intro j
    rcases lt_or_ge j k with hj|hj
    · exact hτ.dominated j hj
    rw [hτ.empty j hj]
    exact bot_le
  rw [hr']
  exact deficit (c:=fun i => observedCount α k (observed s hα hi k l M (N (φ i)) (W (φ i))))
    hp (h.observations hp (fun i => W (φ i)) (fun i => hw (φ i))) hr

end XXZ.Step70.Angles.Potential
end
