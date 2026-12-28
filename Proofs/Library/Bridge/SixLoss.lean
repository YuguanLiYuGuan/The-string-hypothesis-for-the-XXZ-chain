import Bridge.SixGiven
import AnnalsGibbs.ClaudeTBAPairs

/-!
Theorem 6.2 at one sample: the strings that are given up, 13c_distinct.tex:216-233 and 245-259.

Fix a type i, an interval of centres and a radius R smaller than half the spacing of the positions of row i.  A string of type i
that is not alone (`Alone`) has a dilated disc within R of its centre, or a root within R that belongs to no string of a finite
list T₁ of types (`foreign`), or an available position of another row k ∈ T ∪ T₁ within 2R.  Each case is counted by the spacing.

Main results: `alone_of`, `not_alone_le`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter Metric Function
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Trunc

variable {X Z ι : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Z] {φ : ℝ → X} {len : ι → ℕ} {hgt : ι → ℕ → Z}
  {T T₁ : Finset ι} {n : ℕ} {w : Fin n → Option (X × Z)} {Ψ : ι → ℂ → ℂ} {S : Strings len X n} {s : Fin S.m}
  {a₁ a₂ x₁ x₂ x η e R σ₀ : ℝ} {G : Set X} {A : Set ℂ} {f : ι → ℂ → ℝ} {i : ι}

/-- The roots over G that belong to no string with a type in T₁. -/
def foreign (S : Strings len X n) (w : Fin n → Option (X × Z)) (G : Set X) (T₁ : Finset ι) : Set (Fin n) :=
  {j | (∃ q, w j = some q ∧ q.1 ∈ G) ∧ ∀ s k, S.a s k = j → S.t s ∉ T₁}

section Sample
variable (hlift : ∀ (x : ℝ) (ξ : X), ∃ y, φ y = ξ ∧ |y - x| ≤ dist ξ (φ x)) (hG : φ '' Ioo a₁ a₂ ⊆ G)
  (hS : S.Near hgt G w η) (hSep : Sep S) (hpos : ∀ s, ∀ y ∈ Ioo a₁ a₂, φ y = S.c s → Pos (Ψ (S.t s)) y)
  (hη : η ≤ R) (he : e ≤ R) (hσR : 2*R < σ₀)
  (hsp : ∀ y ∈ Ioo a₁ a₂, ∀ y' ∈ Ioo a₁ a₂, Pos (Ψ i) y → Pos (Ψ i) y' → y ≠ y' → σ₀ ≤ dist y y')
  (hf : ∀ i₂ ∈ T, ∀ z : ℂ, z.re ∈ Ioo a₁ a₂ → |z.im| ≤ R → 1 + Ψ i₂ z = 0 → Pos (Ψ i₂) (f i₂ z) ∧ dist z (f i₂ z : ℂ) ≤ e)
  (hfi : ∀ i₂ ∈ T, InjOn (f i₂) {z | z.re ∈ Ioo a₁ a₂ ∧ |z.im| ≤ R ∧ 1 + Ψ i₂ z = 0}) (hiT : i ∈ T)

include hlift hG hS hSep hpos hη he hσR hsp hf hfi hiT in
/-- **A string is alone** (13c_distinct.tex:245-259) if there are no point of A, no foreign root and no position of another row
of T ∪ T₁ near its centre x. -/
theorem alone_of (hi : S.t s = i) (hx : φ x = S.c s) (h0 : 0 ≤ R) (h1 : a₁ + 2*R < x) (h2 : x + 2*R < a₂)
    (n1 : ∀ z ∈ A, R < dist z (x:ℂ)) (n2 : ∀ j ∈ foreign S w G T₁, ∀ q, w j = some q → R < dist q.1 (φ x))
    (n3 : ∀ i₂, i₂ ∈ T ∨ i₂ ∈ T₁ → i₂ ≠ i → ∀ y ∈ Ioo a₁ a₂, Pos (Ψ i₂) y → 2*R < |x - y|) :
    Alone φ w T Ψ A S s x R e := by
  subst hi
  have hxI : x ∈ Ioo a₁ a₂ := ⟨by linarith, by linarith⟩
  have hxP := hpos s x hxI hx
  have near : ∀ {y : ℝ}, |y - x| ≤ 2*R → y ∈ Ioo a₁ a₂ := fun {y} h => by
    have := abs_le.1 h
    exact ⟨by linarith, by linarith⟩
  -- a position of the same row within 2R is x
  have same : ∀ {y : ℝ}, |y - x| ≤ 2*R → Pos (Ψ (S.t s)) y → y = x := fun {y} h hy => by
    by_contra hne
    have := hsp y (near h) x hxI hy hxP hne
    rw [Real.dist_eq] at this
    linarith
  -- the zeros of 1 + Ψ_k near x
  have zeros : ∀ i₂ ∈ T, ∀ z : ℂ, dist z (x:ℂ) ≤ R → 1 + Ψ i₂ z = 0 →
      i₂ = S.t s ∧ f i₂ z = x ∧ dist z (x:ℂ) ≤ e := fun i₂ hi₂ z hz hz0 => by
    obtain ⟨c1, c2⟩ := hf i₂ hi₂ z (near ((re_le z x).trans (by linarith))) ((im_le z x).trans hz) hz0
    have c3 : |f i₂ z - x| ≤ 2*R := by
      have b1 := dist_triangle ((f i₂ z : ℝ) : ℂ) z (x:ℂ)
      rw [dist_comm _ z, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq] at b1
      linarith
    by_cases h : i₂ = S.t s
    · subst h
      have c4 := same c3 c1
      exact ⟨rfl, c4, by rwa [c4] at c2⟩
    · have := n3 i₂ (Or.inl hi₂) h _ (near c3) c1
      rw [abs_sub_comm] at this
      linarith
  refine ⟨n1, fun j q hj hq => ?_, fun i₂ hi₂ z hz hz0 => ?_, fun z z' hz hz' hz0 hz0' => ?_⟩
  · by_cases h : ∃ s' k, S.a s' k = j ∧ S.t s' ∈ T₁
    · obtain ⟨s', k, rfl, hs'⟩ := h
      obtain ⟨q', b1, -, b3⟩ := hS.2 s' k
      obtain rfl : q = q' := Option.some_injective _ (hj.symm.trans b1)
      rw [Prod.dist_eq] at b3
      have b4 : dist (S.c s') (φ x) ≤ 2*R := by
        have := dist_triangle (S.c s') q.1 (φ x)
        rw [dist_comm (S.c s') q.1] at this
        linarith [(le_max_left _ _).trans b3]
      obtain ⟨y, c1, c2⟩ := hlift x (S.c s')
      have c3 := c2.trans b4
      have c4 := hpos s' y (near c3) c1
      by_cases h : S.t s' = S.t s
      · have c5 : y = x := same c3 (h ▸ c4)
        have c6 : s' = s := hSep s' s h (by rw [← c1, c5, hx])
        subst c6
        exact ⟨k, rfl⟩
      · have := n3 _ (Or.inr hs') h y (near c3) c4
        rw [abs_sub_comm] at this
        linarith
    · obtain ⟨y, c1, c2⟩ := hlift x q.1
      refine absurd (n2 j ⟨⟨q, hj, ?_⟩, fun s' k hk hs' => h ⟨s', k, hk, hs'⟩⟩ q hj) (not_lt.2 hq)
      exact c1 ▸ hG (mem_image_of_mem φ (near (c2.trans (hq.trans (by linarith)))))
  · obtain ⟨c1, -, c3⟩ := zeros i₂ hi₂ z hz hz0
    exact ⟨c1, c3⟩
  · have h : ∀ z : ℂ, dist z (x:ℂ) ≤ R → 1 + Ψ (S.t s) z = 0 →
        z ∈ {z : ℂ | z.re ∈ Ioo a₁ a₂ ∧ |z.im| ≤ R ∧ 1 + Ψ (S.t s) z = 0} :=
      fun z hz hz0 => ⟨near ((re_le z x).trans (by linarith)), (im_le z x).trans hz, hz0⟩
    exact hfi _ hiT (h z hz hz0) (h z' hz' hz0') ((zeros _ hiT z hz hz0).2.1.trans (zeros _ hiT z' hz' hz0').2.1.symm)

include hlift hG hS hSep hpos hη he hσR hsp hf hfi hiT in
/-- **The number of the strings that are not alone** (13c_distinct.tex:245-259).  Let the set A be covered by finitely many
bounded sets D.  The strings of type i with centre over [x₁,x₂] that are not alone are at most: those with centre within R of a
set D, one for each foreign root, and one for each pair of a position of row i and a position of another row of T ∪ T₁ at
distance ≤ 2R. -/
theorem not_alone_le [DecidableEq ι] (hφ : InjOn φ (Ioo a₁ a₂)) (h0 : 0 ≤ R) (h1 : a₁ + 2*R < x₁) (h2 : x₂ + 2*R < a₂)
    (𝔐 : Finset (Set ℂ)) (hA : ∀ z ∈ A, ∃ D ∈ 𝔐, z ∈ D) (hb : ∀ D ∈ 𝔐, Bornology.IsBounded D)
    (hfin : ∀ i₂ ∈ (T ∪ T₁).erase i,
      (Pairs.Close {y ∈ Icc a₁ a₂ | Pos (Ψ i) y} {y ∈ Icc a₁ a₂ | Pos (Ψ i₂) y} (2*R)).Finite) :
    ({s | S.t s = i ∧ ∃ x ∈ Icc x₁ x₂, φ x = S.c s ∧ ¬ Alone φ w T Ψ A S s x R e}.ncard : ℝ) ≤
      ∑ D ∈ 𝔐, (1 + 2 * (diam D + 2*R) / σ₀) + (foreign S w G T₁).ncard + ∑ i₂ ∈ (T ∪ T₁).erase i,
        ((Pairs.Close {y ∈ Icc a₁ a₂ | Pos (Ψ i) y} {y ∈ Icc a₁ a₂ | Pos (Ψ i₂) y} (2*R)).ncard : ℝ) := by
  classical
  set B : Set (Fin S.m) := {s | S.t s = i ∧ ∃ x ∈ Icc x₁ x₂, φ x = S.c s ∧ ¬ Alone φ w T Ψ A S s x R e} with hB
  have hσ : 0 < σ₀ := by linarith
  have hξ : ∀ s, ∃ x, s ∈ B → S.t s = i ∧ x ∈ Icc x₁ x₂ ∧ φ x = S.c s ∧ ¬ Alone φ w T Ψ A S s x R e := fun s => by
    by_cases h : s ∈ B
    · obtain ⟨x, hx⟩ := h.2
      exact ⟨x, fun _ => ⟨h.1, hx⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ξ hξ using hξ
  have hI : ∀ s ∈ B, ξ s ∈ Ioo a₁ a₂ := fun s hs => by
    obtain ⟨-, h, -⟩ := hξ s hs
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hP : ∀ s ∈ B, Pos (Ψ i) (ξ s) := fun s hs => by
    have := hpos s _ (hI s hs) (hξ s hs).2.2.1
    rwa [(hξ s hs).1] at this
  have hinj : ∀ s ∈ B, ∀ s' ∈ B, ξ s = ξ s' → s = s' := fun s hs s' hs' h =>
    hSep s s' ((hξ s hs).1.trans (hξ s' hs').1.symm) (by rw [← (hξ s hs).2.2.1, h, (hξ s' hs').2.2.1])
  have hsep : ∀ s ∈ B, ∀ s' ∈ B, dist (ξ s) (ξ s') < σ₀ → s = s' := fun s hs s' hs' h => by
    by_contra hne
    exact absurd (hsp _ (hI s hs) _ (hI s' hs') (hP s hs) (hP s' hs') fun h' => hne (hinj s hs s' hs' h')) (not_le.2 h)
  let B1 : Set ℂ → Set (Fin S.m) := fun D => {s ∈ B | ∃ z ∈ D, dist z (ξ s : ℂ) ≤ R}
  let B2 : Set (Fin S.m) := {s ∈ B | ∃ j ∈ foreign S w G T₁, ∃ q, w j = some q ∧ dist q.1 (φ (ξ s)) ≤ R}
  let B3 : ι → Set (Fin S.m) := fun i₂ => {s ∈ B | ∃ y ∈ Ioo a₁ a₂, Pos (Ψ i₂) y ∧ |ξ s - y| ≤ 2*R}
  have hcov : B ⊆ ((⋃ D ∈ 𝔐, B1 D) ∪ B2) ∪ ⋃ i₂ ∈ (T ∪ T₁).erase i, B3 i₂ := fun s hs => by
    by_contra h
    simp only [mem_union, mem_iUnion, not_or, not_exists] at h
    obtain ⟨⟨g1, g2⟩, g3⟩ := h
    obtain ⟨c1, c2, c3, c4⟩ := hξ s hs
    refine c4 (alone_of (T₁ := T₁) hlift hG hS hSep hpos hη he hσR hsp hf hfi hiT c1 c3 h0 (by linarith [c2.1])
      (by linarith [c2.2])
      (fun z hz => ?_) (fun j hj q hq => ?_) fun i₂ hi₂ hne y hy hyP => ?_)
    · obtain ⟨D, hD, hz'⟩ := hA z hz
      by_contra h
      exact g1 D hD ⟨hs, z, hz', not_lt.1 h⟩
    · by_contra h
      exact g2 ⟨hs, j, hj, q, hq, not_lt.1 h⟩
    · by_contra h
      exact g3 i₂ (Finset.mem_erase.2 ⟨hne, Finset.mem_union.2 hi₂⟩) ⟨hs, y, hy, hyP, not_lt.1 h⟩
  have b1 : ∀ D ∈ 𝔐, ((B1 D).ncard : ℝ) ≤ 1 + 2 * (diam D + 2*R) / σ₀ := fun D hD => by
    have hd : (0:ℝ) ≤ diam D := diam_nonneg
    rcases (B1 D).eq_empty_or_nonempty with h | ⟨s₀, hs₀, z₀, hz₀, hd₀⟩
    · rw [h, ncard_empty, Nat.cast_zero]
      positivity
    · have h3 : ξ '' B1 D ⊆ Icc (ξ s₀ - (diam D + 2*R)) (ξ s₀ + (diam D + 2*R)) := by
        rintro _ ⟨s, ⟨hs, z, hz, hd'⟩, rfl⟩
        have c1 := dist_triangle4 (ξ s : ℂ) z z₀ (ξ s₀ : ℂ)
        rw [dist_comm _ z, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq] at c1
        have c2 := abs_le.1 (c1.trans (add_le_add (add_le_add hd' (dist_le_diam_of_mem (hb D hD) hz hz₀)) hd₀))
        exact ⟨by linarith, by linarith⟩
      have h4 := (Pairs.card_sep hσ (by linarith) h3 fun y hy y' hy' h => ?_).2
      · have h5 : InjOn ξ (B1 D) := fun s hs s' hs' => hinj s hs.1 s' hs'.1
        rw [h5.ncard_image] at h4
        refine h4.trans (le_of_eq ?_)
        congr 2
        ring
      · obtain ⟨s, hs, rfl⟩ := hy
        obtain ⟨s', hs', rfl⟩ := hy'
        have := hsp _ (hI s hs.1) _ (hI s' hs'.1) (hP s hs.1) (hP s' hs'.1) h.ne
        rwa [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.2 h)] at this
  have b2 : B2.ncard ≤ (foreign S w G T₁).ncard := by
    have hj : ∀ s, ∃ j, s ∈ B2 → j ∈ foreign S w G T₁ ∧ ∃ q, w j = some q ∧ dist q.1 (φ (ξ s)) ≤ R := fun s => by
      by_cases h : s ∈ B2
      · obtain ⟨j, hj⟩ := h.2
        exact ⟨j, fun _ => hj⟩
      · by_cases hn : Nonempty (Fin n)
        · exact ⟨hn.some, fun h' => absurd h' h⟩
        · exact absurd ⟨S.a s ⟨0, S.pos s⟩⟩ hn
    choose j hj using hj
    refine ncard_le_ncard_of_injOn j (fun s hs => (hj s hs).1) (fun s hs s' hs' h => ?_) (toFinite _)
    obtain ⟨-, q, c1, c2⟩ := hj s hs
    obtain ⟨-, q', c1', c2'⟩ := hj s' hs'
    obtain rfl : q = q' := Option.some_injective _ (c1.symm.trans ((congrArg w h).trans c1'))
    obtain ⟨y, d1, d2⟩ := hlift (ξ s) q.1
    obtain ⟨y', d1', d2'⟩ := hlift (ξ s') q.1
    have d3 := abs_le.1 (d2.trans c2)
    have d3' := abs_le.1 (d2'.trans c2')
    obtain ⟨-, g1, -⟩ := hξ s hs.1
    obtain ⟨-, g1', -⟩ := hξ s' hs'.1
    have d4 : y = y' := hφ ⟨by linarith [g1.1], by linarith [g1.2]⟩ ⟨by linarith [g1'.1], by linarith [g1'.2]⟩ (d1.trans d1'.symm)
    subst d4
    refine hsep s hs.1 s' hs'.1 ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have b3 : ∀ i₂ ∈ (T ∪ T₁).erase i, (B3 i₂).ncard ≤
      (Pairs.Close {y ∈ Icc a₁ a₂ | Pos (Ψ i) y} {y ∈ Icc a₁ a₂ | Pos (Ψ i₂) y} (2*R)).ncard := fun i₂ hi₂ => by
    have hy : ∀ s, ∃ y, s ∈ B3 i₂ → y ∈ Ioo a₁ a₂ ∧ Pos (Ψ i₂) y ∧ |ξ s - y| ≤ 2*R := fun s => by
      by_cases h : s ∈ B3 i₂
      · obtain ⟨y, hy⟩ := h.2
        exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose y hy using hy
    refine ncard_le_ncard_of_injOn (fun s => (ξ s, y s)) (fun s hs => ?_) (fun s hs s' hs' h => ?_) (hfin i₂ hi₂)
    · obtain ⟨c1, c2, c3⟩ := hy s hs
      exact ⟨⟨Ioo_subset_Icc_self (hI s hs.1), hP s hs.1⟩, ⟨Ioo_subset_Icc_self c1, c2⟩, c3⟩
    · exact hinj s hs.1 s' hs'.1 (congrArg Prod.fst h)
  have c1 : (B.ncard : ℝ) ≤ (((⋃ D ∈ 𝔐, B1 D).ncard + B2.ncard + (⋃ i₂ ∈ (T ∪ T₁).erase i, B3 i₂).ncard : ℕ) : ℝ) := by
    exact_mod_cast (ncard_le_ncard hcov (toFinite _)).trans ((ncard_union_le _ _).trans
      (Nat.add_le_add_right (ncard_union_le _ _) _))
  have c2 : ((⋃ D ∈ 𝔐, B1 D).ncard : ℝ) ≤ ∑ D ∈ 𝔐, (1 + 2 * (diam D + 2*R) / σ₀) :=
    le_trans (by exact_mod_cast Finset.set_ncard_biUnion_le 𝔐 B1) (Finset.sum_le_sum b1)
  have c3 : ((⋃ i₂ ∈ (T ∪ T₁).erase i, B3 i₂).ncard : ℝ) ≤ ∑ i₂ ∈ (T ∪ T₁).erase i,
      ((Pairs.Close {y ∈ Icc a₁ a₂ | Pos (Ψ i) y} {y ∈ Icc a₁ a₂ | Pos (Ψ i₂) y} (2*R)).ncard : ℝ) := by
    exact_mod_cast (Finset.set_ncard_biUnion_le ((T ∪ T₁).erase i) B3).trans (Finset.sum_le_sum b3)
  have c4 : (B2.ncard : ℝ) ≤ (foreign S w G T₁).ncard := by exact_mod_cast b2
  push_cast at c1
  linarith

end Sample

#print axioms alone_of
#print axioms not_alone_le
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
