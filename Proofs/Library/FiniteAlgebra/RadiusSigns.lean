import XXZ.PhaseThreeRadiusPath
import XXZ.PhaseThreeTangentSource

/-! StepElevenPair.of_pairs and StepElevenRigidity.oriented, in the
form sufficient for the separation of columns. The comparisons still
needed along the segment concern only occupied multisets and occupied
negative endpoints with a strictly higher level. -/
noncomputable section
open Filter Polynomial Complex
open scoped Topology
namespace XXZ.Arithmetic.Exterior
open Step33 Step37 Step61.Fixed.Comparison Step61.Fixed.Anchor
open FusionPhysicalFrozenShift
variable {n : ℕ} {b : ℂ} {p t : ℕ → Line n}

/-- Two consequences of continuation to the other real anchor point
in the same connected component. These are explicit hypotheses. -/
structure RowComparison (n : ℕ) (b : ℂ) : Prop where
  occupied : ∀ {p t : ℕ → Line n} (s : Sheet p) (u : Sheet t),
    (∀ i, Joined b (p i) (t i)) → s.O = u.O
  oriented : ∀ {p t : ℕ → Line n} (s : Sheet p) (_u : Sheet t),
    (∀ i, Joined b (p i) (t i)) → ∀ j, -1 ∈ s.O j →
      0 < height s.f (j.val+1) → (∀ᶠ i in atTop, endValue j (t i) ≠ 0) →
      ∃ᶠ i in atTop, 0 ≤ (endValue j (p i) / endValue j (t i)).re

theorem Joined.q_eq {x y : Line n} (j : Joined b x y) : x.q = y.q := by
  obtain ⟨a,ha,hb,_⟩ := j
  rw [Line.q,Line.q,ha,hb]

def restrictSheet (s : Sheet p) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Sheet (fun i => p (φ i)) where
  f := s.f
  b := s.b
  germ := ⟨fun i => s.germ.roots (φ i),hφ.eventually s.germ.representation,
    fun j => (s.germ.leading j).comp hφ⟩
  small := s.small.comp hφ
  nz := s.nz

def Read (s : Sheet p) (r : Fin (2*n) → ℂ) :=
  ∀ j, evenRow j = true → Tendsto (fun i => endScaled s.shape j (p i)) atTop (𝓝 (r j))

theorem Read.square {s : Sheet p} {r : Fin (2*n) → ℂ}
    (h : Read s r) (j : Fin (2*n)) (hm : -1 ∈ s.O j) :
    (r j)^2 = (s.B j).eval (-1)/2 := by
  have ac : 0 < height s.f j.val :=
    ShapeData.occupied s.data (Multiset.card_pos_iff_exists_mem.mpr ⟨_,hm⟩)
  have he := ShapeData.regular s.data (r:=j.val) hm
  have ev : evenRow j = true := decide_eq_true (Nat.even_iff.mp he)
  let S := {z : ℂ | Tendsto
      (fun k => (p k).q^(-(H s.shape j:ℤ)) * Fused.value (p k) (j.val+1) z) atTop
      (𝓝 (z^(2*n-H s.shape j)*(s.B j).eval z))}
  have hS : S.Infinite := Set.infinite_iff_frequently_cofinite.mpr
    (s.low j (s.live.mpr ac)).frequently
  have hh := Fused.signed_sq (B := s.B j) s.small he
    (size_le s.area j).2 (ShapeData.parity s.data s.total j ev) hS (fun _ hz => hz)
  exact tendsto_nhds_unique ((h j ev).pow 2) hh

theorem Read.ne {s : Sheet p} {r : Fin (2*n) → ℂ}
    (h : Read s r) (j : Fin (2*n)) (hm : -1 ∈ s.O j) : r j ≠ 0 := by
  have ac : 0 < height s.f j.val :=
    ShapeData.occupied s.data (Multiset.card_pos_iff_exists_mem.mpr ⟨_,hm⟩)
  exact ((s.row j ac).endpoint hm (h.square j hm)).1

theorem RowComparison.equal {s : Sheet p} {u : Sheet t}
    (c : RowComparison n b) (joined : ∀ i, Joined b (p i) (t i))
    {r r' : Fin (2*n) → ℂ} (x : Read s r) (y : Read u r')
    (j : Fin (2*n)) (hm : -1 ∈ s.O j) : r j = r' j := by
  have ho := c.occupied s u joined
  have hs : s.shape = u.shape := funext fun i => congrArg Multiset.card (congrFun ho i)
  have hB : s.B j = u.B j := by rw [Sheet.B,Sheet.B,ho,hs]
  have hm' : -1 ∈ u.O j := by rwa [←ho]
  have ev : evenRow j = true :=
    decide_eq_true (Nat.even_iff.mp (ShapeData.regular s.data (r:=j.val) hm))
  have hx := x j ev
  have hy := y j ev
  rw [←hs] at hy
  rcases Nat.eq_zero_or_pos (height s.f (j.val+1)) with hz|live
  · have e := s.atShift_limit (j.val+1+1) (-1)
    have e' := s.second_limit u ho (j.val+1+1) (-1)
    simp only [RowDiff.above_empty hz,s.tip_eq_end j] at e e'
    exact (tendsto_nhds_unique hx e).trans (tendsto_nhds_unique hy e').symm
  have ny := y.ne j hm'
  have sq := x.square j hm
  rw [hB,←y.square j hm'] at sq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
  · exact e
  exfalso
  have dn : ∀ᶠ i in atTop, endValue j (t i) ≠ 0 := by
    filter_upwards [hy.eventually_ne ny] with i hi
    exact right_ne_zero_of_mul hi
  have hrat : Tendsto (fun i => endValue j (p i)/endValue j (t i)) atTop (𝓝 (-1)) := by
    have hh := hx.div hy ny
    rw [e,neg_div,div_self ny] at hh
    apply hh.congr'
    filter_upwards with i
    change endScaled s.shape j (p i) / endScaled s.shape j (t i) = _
    rw [endScaled,endScaled,(joined i).q_eq,mul_div_mul_left _ _ (zpow_ne_zero _ (t i).q_ne)]
  have hneg := (continuous_re.continuousAt.tendsto.comp hrat).eventually
    (gt_mem_nhds (by norm_num : (-1:ℂ).re < 0))
  obtain ⟨i,h₁,h₂⟩ := ((c.oriented s u joined j hm live dn).and_eventually hneg).exists
  exact h₂.not_ge h₁

theorem RowComparison.separated {s : Sheet p} {u : Sheet t}
    (c : RowComparison n b) (hb : ‖exp (-b)‖ ≤ 1/4294967296)
    (h : Sheet.separates n) (joined : ∀ i, Joined b (p i) (t i))
    {r r' : Fin (2*n) → ℂ} (x : Read s r) (y : Read u r')
    {a : ℂ} (l : Tendsto (fun i => globalValue (p i)) atTop (𝓝 a))
    (ne : ∀ i, FcWronskian.A n (p i).w ≠ FcWronskian.A n (t i).w) : False := by
  have ho := c.occupied s u joined
  have l' : Tendsto (fun i => globalValue (t i)) atTop (𝓝 a) :=
    l.congr' (Eventually.of_forall fun i => (joined i).common hb)
  exact h s u ho (fun i => (joined i).q_eq)
    (s.endpoints u ho x y l l' x.square (c.equal joined x y)) ne

end XXZ.Arithmetic.Exterior
