import XXZ.PhaseFourGAngleWeakCross

/-! Step 70, step70_assignment.md §5. Choose a fixed auxiliary
window whose unassigned proportion is as small as prescribed.
The spacing constants used for the deletion are those of the
original target window. A diagonal choice suffices for every
retained sequence, with its original chain lengths. -/
noncomputable section
open Real Set Filter Metric Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Harmonic

variable {α a l M L U C ε c : ℝ} {k m n : ℕ}
  {X Y Z : ℕ → Finset ℝ} {R : ℕ → DetRow} {P : ℂ[X]}

structure Retention (n : ℕ) (R : ℕ → DetRow) (k : ℕ) (X Z : ℕ → Finset ℝ)
    (a l ε : ℝ) (P : ℂ[X]) : Prop where
  subset : ∀ j < k, Z j ⊆ X j
  count : ∀ j < k, (X j).card ≤ (Z j).card + ε*(n:ℝ)
  separated : Separated n R k Z a l
  roots : ∃ z, Lifted n R k Z a P z ∧ Isolated n R k Z P z

theorem retain (hk : k ≤ m) (hC : 0 < C) (hn : 4*C < n) (hl : L ≤ l)
    (hX : ∀ j < k, X j ⊆ Y j) (hL : ∀ j < k, ∀ x ∈ X j, l ≤ x)
    (hspace : ∀ j < k, Spaced (X j) (fun _ => ()) id (n*C))
    (hconf : ∀ j < k, (conflicts n m Y j).card < ε/2*(n:ℝ))
    (hsize : 1-ε/2 < (Fintype.card (Member R m (kept n m Y)):ℝ)/n)
    (hm : P.Monic) (hd : P.natDegree = n)
    {z : Member R m (kept n m Y) → ℂ} (hz : Lifted n R m (kept n m Y) a P z)
    (hs : Separated n R m (kept n m Y) a L) :
    ∃ Z, Retention n R k X Z a l ε P := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hrem : ((residual P z).card:ℝ) < ε/2*n := by
    have he : (n:ℝ) = Fintype.card (Member R m (kept n m Y)) + ((residual P z).card:ℝ) := by
      exact_mod_cast hz.residual_count hs hm hd
    rw [lt_div_iff₀ hn'] at hsize
    linarith
  let Z := shielded C n (residual P z) X (kept n m Y)
  have hZ (j) : Z j ⊆ X j := shielded_target _ _ _ _ _ _
  obtain ⟨u,hu,hs',hi⟩ := shielded_isolated (X:=X) hk hC hn hz hs
  refine ⟨Z,fun j _ => hZ j,?_,?_,u,hu,hi⟩
  · intro j hj
    have h : (X j).card ≤ (Z j).card + (conflicts n m Y j).card + (residual P z).card :=
      shielded_loss hC (Nat.cast_pos.mp hn') j (hspace _ hj) (hX _ hj)
    have h' := (Nat.cast_le (α:=ℝ)).mpr h
    push_cast at h'
    linarith [hconf j hj]
  exact ⟨fun i => hL i.1 i.1.isLt _ (hZ _ i.2.property),hs'.small.trans_le (by linarith),
    hs'.period,hs'.square,hs'.fourth,hs'.angular,hs'.real⟩

namespace WindowRows

variable {β : ℕ → ℝ} {E : ∀ n, Finset (Word n)}
  {d : ∀ n, Step65.Physical.Data n (β n)} {S T : CentreSets}
  {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α}
  {N : ℕ → ℕ} {w : ∀ i, Word (N i)}
  (h : WindowRows d hα hi l M E S)
  (hn : Tendsto N atTop atTop) (hw : ∀ᶠ i in atTop, w i ∉ E (N i))

include h hn hw

theorem spacing_all (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ j < k, Spaced (S j (N i) (w i)) (fun _ => ()) id (N i*C) := by
  choose B hB hs using h.spacing hn hw
  let C := 1 + ∑ j ∈ Finset.range k, B j
  have hp : 0 ≤ ∑ j ∈ Finset.range k, B j := Finset.sum_nonneg fun _ _ => (hB _).le
  refine ⟨C,by unfold C;positivity,?_⟩
  filter_upwards [(eventually_all_finset (Finset.range k)).mpr fun j _ => hs j] with i hi j hj
  have h₁ := hi j (Finset.mem_range.mpr hj)
  have h₂ : B j ≤ C := (Finset.single_le_sum (f:=B) (fun _ _ => (hB _).le)
    (Finset.mem_range.mpr hj)).trans (le_add_of_nonneg_left zero_le_one)
  intro x hx y hy he hne
  exact (h₁ x hx y hy he hne).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)) (abs_nonneg _))

theorem retained_window (k : ℕ) (hβ : Tendsto β atTop (𝓝 α))
    (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1) (hi' : ∀ n, Irrational (β n)) (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n)) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∃ Z, Retention (N i) (ordinaryRow α) k (rowSets S (w i)) Z
      (β (N i)) l ε (Q (N i) ((d (N i)).w (w i))) := by
  obtain ⟨C,hC,hs⟩ := h.spacing_all hn hw k
  have h₁ := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hn
  have h₂ : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₃ := targetMass_tendsto hα hi
  obtain ⟨m,hk,hm',hl,hM,hMass⟩ := ((eventually_ge_atTop k).and
    ((eventually_gt_atTop (0:ℕ)).and ((h₂.eventually_lt_const h.lower).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop M)).and
        (h₃.eventually_const_lt (show 1-ε/2 < 1 by linarith)))))).exists
  obtain ⟨T,hT,hST⟩ := h.enlarge hβ hm hi' hc ht (by positivity) hl hM
  have hcard := hT.kept_total hn hw m
  have hconf := (eventually_all_finset (Finset.range k)).mpr (fun j _ =>
    (hT.conflicts_limit hn hw m j).eventually_lt_const (half_pos he))
  have hlow := (eventually_all_finset (Finset.range k)).mpr (fun j _ => h.mem hn hw j)
  filter_upwards [hs,h₁.eventually (eventually_gt_atTop (4*C)),hcard.eventually_const_lt hMass,
    hconf,hlow,hT.separated hn hw m hβ,hT.lifts hn hw m] with i hs hn' hq hconf hl' hsep hroot
  let Y := rowSets T (w i)
  have hv : ∀ j < m, kept (N i) m Y j ⊆ kept (N i) m Y j := fun _ _ => Finset.Subset.refl _
  obtain ⟨z,hz⟩ := hroot _ hv
  obtain ⟨hp,hd⟩ := Q_leading (N i) ((d (N i)).w (w i))
  have hn'' : 4*C < (N i:ℝ) := hn'
  exact retain hk hC hn'' hl.le (fun j _ => hST j (N i) (w i))
    (fun j hj _ hx => (hl' j (Finset.mem_range.mpr hj) _ hx).1) hs
    (fun j hj => (div_lt_iff₀ (show 0 < (N i:ℝ) by linarith)).mp
      (hconf j (Finset.mem_range.mpr hj))) hq hp hd hz (hsep _ hv)


theorem retained (k : ℕ) (hβ : Tendsto β atTop (𝓝 α))
    (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1) (hi' : ∀ n, Irrational (β n)) (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n)) :
    ∃ (Z : ℕ → ℕ → Finset ℝ) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, Retention (N i) (ordinaryRow α) k (rowSets S (w i)) (Z i)
        (β (N i)) l (δ i) (Q (N i) ((d (N i)).w (w i))) := by
  let F := fun i Z δ => Retention (N i) (ordinaryRow α) k (rowSets S (w i)) Z
    (β (N i)) l δ (Q (N i) ((d (N i)).w (w i)))
  obtain ⟨p,hp,hp'⟩ := increasing_precision
    (P:=fun p i => ∃ Z, F i Z (1/(p:ℝ))) (fun p hpos =>
      h.retained_window hn hw k hβ hm hi' hc ht (by positivity))
  let δ := fun i => 1/(p i:ℝ)
  let Z := fun i => if he : ∃ Z, F i Z (δ i) then he.choose else fun _ => ∅
  refine ⟨Z,δ,tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hp),?_⟩
  filter_upwards [hp'] with i hi
  change ∃ Y, F i Y (δ i) at hi
  change F i (Z i) (δ i)
  simpa only [Z,dite_eq_left hi] using hi.choose_spec

theorem retained_count {k : ℕ} {Z : ℕ → ℕ → Finset ℝ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hr : ∀ᶠ i in atTop, Retention (N i) (ordinaryRow α) k (rowSets S (w i)) (Z i)
      (β (N i)) l (δ i) (Q (N i) ((d (N i)).w (w i)))) (j : ℕ) (hj : j < k) :
    Tendsto (fun i => ((Z i j).card:ℝ)/N i) atTop (𝓝 (targetRow α l M j)) := by
  have ht := h.count hn hw j
  have hl := ht.sub hδ
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht ?_ ?_
  · filter_upwards [hr,hn.eventually (eventually_gt_atTop 0)] with i hi hp
    have hpos : 0 < (N i:ℝ) := Nat.cast_pos.mpr hp
    rw [sub_le_iff_le_add,div_le_iff₀ hpos,add_mul,div_mul_cancel₀ _ hpos.ne']
    exact hi.count j hj
  filter_upwards [hr] with i hi
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hi.subset j hj)))
    (Nat.cast_nonneg _)

end WindowRows
end XXZ.Step70.Angles.Potential
end
