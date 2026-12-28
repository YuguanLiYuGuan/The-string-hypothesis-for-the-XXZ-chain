import XXZ.PhaseFourSiteStripLine

/-! Step 69 §5. Iterate (13) in blocks of 3M physical sites.
The final incomplete block only uses (12). The projection after
every local action has no effect on the quotient. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step61.Site.Fusion.Spin
variable {M : ℕ} {η v : ℂ} {r C : ℝ} {Q : EndSpace M → ℝ}

theorem residue_trace (G : EndSpace M) : (residue G).trace = 0 := by
  have hn : ((M:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
  rw [residue,trace_sub,trace_smul,trace_one,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
    smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]

theorem residue_quotient (hp : Regular M η) (G : EndSpace M) :
    quotientMap M η (residue G) = quotientMap M η G := by
  have h : quotientMap M η 1 = 0 := (quotientMap_kernel hp 1).mpr ⟨1,(one_smul _ _).symm⟩
  rw [residue,map_sub,map_smul,h,smul_zero,sub_zero]

theorem paths_add_le (h : ∀ G : EndSpace M, G.trace=0 → paths η v Q (3*M) G ≤ C*Q G)
    (k : ℕ) (G : EndSpace M) (hg : G.trace=0) :
    paths η v Q (k+3*M) G ≤ C * paths η v Q k G := by
  induction k generalizing G with
  | zero => rw [zero_add];exact h G hg
  | succ k ih =>
    rw [Nat.succ_add,paths,paths,Finset.mul_sum]
    exact sum_le_sum fun i _ => ih _ (residue_trace _)

theorem Conservation.blocks (h : Conservation η v Q) (hm : 0<M) (hr : 0 ≤ r)
    (hb : ∀ G : EndSpace M, G.trace=0 → paths η v Q (3*M) G ≤
      r*(factor M η v ^ (3*M)*Q G)) (k : ℕ) (G : EndSpace M) (hg : G.trace=0) :
    paths η v Q k G ≤ r^(k/(3*M)) * factor M η v^k * Q G := by
  have hf : 0 ≤ factor M η v := by unfold factor;positivity
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases he : k < 3*M
    · rw [Nat.div_eq_of_lt he,pow_zero,one_mul]
      exact h.bound k G
    have hh (X : EndSpace M) (hx : X.trace=0) : paths η v Q (3*M) X ≤
        (r*factor M η v^(3*M)) * Q X := by rw [mul_assoc];exact hb X hx
    let l := k-3*M
    have hl : k = l+3*M := by unfold l;omega
    have hg' := ih l (by omega)
    rw [hl,Nat.add_div_right _ (by omega),pow_add (factor M η v),pow_succ r]
    exact (paths_add_le hh l G hg).trans
      ((mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ r*factor M η v^(3*M))).trans_eq
        (by ring))

def sqNorm (F : After M) : ℝ := ∑ i, ‖F i‖^2

def physicalSum (M : ℕ) (η v : ℂ) : ℕ → After (M+1) → ℝ
  | 0, F => sqNorm (M:=M+1) F
  | k+1, F => ∑ i : Label, physicalSum M η v k (coupled M (M+2) η v F i.1 i.2)

theorem physicalSum_compare {Q : EndSpace (M+1) → ℝ}
    (hp : Regular (M+1) η) (hi : η.re=0) (hv : v.re ≠ 0)
    (hc : ∀ G : EndSpace (M+1), G.trace=0 →
      sqNorm (quotientMap (M+1) η G) ≤ C*Q G)
    (k : ℕ) (G : EndSpace (M+1)) (hg : G.trace=0) :
    physicalSum M η v k (quotientMap (M+1) η G) ≤ C * paths η v Q k G := by
  induction k generalizing G with
  | zero => exact hc _ hg
  | succ k ih =>
    rw [physicalSum,paths,Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [←quotientMap_intertwines hp hi hv,←residue_quotient hp]
    exact ih _ (residue_trace _)

theorem physicalSum_bound {Q : EndSpace (M+1) → ℝ}
    (hp : Regular (M+1) η) (hi : η.re=0) (hv : v.re ≠ 0)
    (h : Conservation η v Q) (hr : 0 ≤ r) (hc : 0 ≤ C)
    (hb : ∀ G : EndSpace (M+1), G.trace=0 → paths η v Q (3*(M+1)) G ≤
      r*(factor (M+1) η v ^ (3*(M+1))*Q G))
    (h₁ : ∀ G : EndSpace (M+1), G.trace=0 → sqNorm (quotientMap (M+1) η G) ≤ C*Q G)
    (h₂ : ∀ G : EndSpace (M+1), G.trace=0 → Q G ≤ C*sqNorm (quotientMap (M+1) η G))
    (k : ℕ) (F : After (M+1)) :
    physicalSum M η v k F ≤ C^2 * r^(k/(3*(M+1))) * factor (M+1) η v^k * sqNorm F := by
  obtain ⟨G,rfl⟩ := quotientMap_surjective hp F
  rw [←residue_quotient hp]
  have hh := h.blocks (by omega) hr hb k (residue G) (residue_trace _)
  have hf := factor_pos (M+1) hi hv
  exact (physicalSum_compare hp hi hv h₁ k _ (residue_trace _)).trans
    ((mul_le_mul_of_nonneg_left (hh.trans
      (mul_le_mul_of_nonneg_left (h₂ _ (residue_trace _)) (by positivity))) hc).trans_eq
        (by ring))

end XXZ.Step61.Site.Fusion.Spin
end

/-! Both the weighted quadratic form and the Euclidean norm of
the quotient coordinates are positive on the trace-zero unit sphere.
Compactness gives a comparison on the same neighborhood as (13). -/
noncomputable section
open Complex Matrix Finset Metric Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Fusion.Spin
variable {T : Type} [TopologicalSpace T] {M : ℕ} {α : T → ℂ} {η : ℂ}

theorem p_continuous (h : Continuous α) (k : ℕ) :
    Continuous (fun t => p (α t) k) := continuous_sinh.comp (continuous_const.mul h)

theorem wt_continuous (h : Continuous α) (hp : ∀ t, Regular M (α t)) (k : ℕ) (hk : k ≤ M) :
    Continuous (fun t => wt M (α t) k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [wt]
    exact ((ih (by omega)).neg.mul (p_continuous h _)).div (p_continuous h _)
      (fun t => hp t _ (by omega) (by omega))

def readNorm (η : ℂ) (G : EndSpace M) := sqNorm (quotientMap M η G)

theorem readNorm_continuous (h : Continuous α) (hp : ∀ t, Regular M (α t)) :
    Continuous (fun q : T × EndSpace M => readNorm (α q.1) q.2) := by
  have hc (i : Fin M × Fin (M+2)) :
      Continuous (fun q : T × EndSpace M => quotientMap M (α q.1) q.2 i) := by
    have hw (k l : ℕ) :
        Continuous (fun q : T × EndSpace M => coeff (pack M (α q.1) q.2) k l) := by
      simp only [coeff,pack,LinearMap.coe_mk,AddHom.coe_mk]
      exact (continuous_snd.matrix_elem _ _).mul
        ((wt_continuous h hp _ (by omega)).comp continuous_fst)
    simp only [quotientMap,projection,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk]
    exact ((p_continuous (h.comp continuous_fst) _).mul (hw _ _)).add
      ((p_continuous (h.comp continuous_fst) _).mul (hw _ _))
  exact continuous_finsetSum _ fun i _ => (hc i).norm.pow 2

theorem readNorm_positive (hp : Regular M η) {G : EndSpace M} (hg : G ≠ 0)
    (ht : G.trace=0) : 0 < readNorm η G := by
  have hx : quotientMap M η G ≠ 0 := by
    intro he
    obtain ⟨b,hb⟩ := (quotientMap_kernel hp G).mp he
    rw [hb,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at ht
    have hz : b=0 := (mul_eq_zero.mp ht).resolve_right (by exact_mod_cast Nat.succ_ne_zero M)
    exact hg (by rw [hb,hz,zero_smul])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  apply sum_pos' (fun _ _ => sq_nonneg _)
  exact ⟨i,mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)⟩

theorem readNorm_smul (η : ℂ) (c : ℂ) (G : EndSpace M) :
    readNorm η (c • G) = ‖c‖^2*readNorm η G := by
  simp [readNorm,sqNorm,mul_pow,Finset.mul_sum]

theorem compare_near {Q W : T → EndSpace M → ℝ} {s : T}
    (hq : Continuous (fun p : T × EndSpace M => Q p.1 p.2))
    (hw : Continuous (fun p : T × EndSpace M => W p.1 p.2))
    (hQ : ∀ t (c : ℂ) G, Q t (c • G)=‖c‖^2*Q t G)
    (hW : ∀ t (c : ℂ) G, W t (c • G)=‖c‖^2*W t G)
    (hp : ∀ G, G ≠ 0 → G.trace=0 → 0 < Q s G)
    (hr : ∀ G, G ≠ 0 → G.trace=0 → 0 < W s G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 s, ∀ G : EndSpace M, G.trace=0 →
      Q t G ≤ C*W t G ∧ W t G ≤ C*Q t G := by
  let K := sphere (0:EndSpace M) 1 ∩ {G : EndSpace M | G.trace=0}
  have hk : IsCompact K := (isCompact_sphere _ _).inter_right
    (isClosed_eq (trace_continuous M) continuous_const)
  have hn (G) (hG : G ∈ K) : G ≠ 0 := by
    intro e
    have he := hG.1
    simp [e] at he
  have hx := hq.comp ((continuous_const (y:=s)).prodMk continuous_id)
  have hy := hw.comp ((continuous_const (y:=s)).prodMk continuous_id)
  have hc : ContinuousOn (fun G => max (Q s G / W s G) (W s G / Q s G)) K :=
    (hx.continuousOn.div hy.continuousOn
      (fun G hG => (hr G (hn _ hG) hG.2).ne')).sup
        (hy.continuousOn.div hx.continuousOn (fun G hG => (hp G (hn _ hG) hG.2).ne'))
  obtain ⟨C,hC⟩ := (hk.image_of_continuousOn hc).bddAbove
  let r := max 0 C + 1
  have he : ∀ᶠ t in 𝓝 s, ∀ G ∈ K, Q t G < r*W t G ∧ W t G < r*Q t G := by
    refine hk.eventually_forall_of_forall_eventually ?_
    intro G hG
    have ha : max (Q s G/W s G) (W s G/Q s G) < r :=
      lt_of_le_of_lt (hC (Set.mem_image_of_mem _ hG)) (by unfold r; linarith [le_max_right 0 C])
    obtain ⟨ha,hb⟩ := max_lt_iff.mp ha
    exact ((isOpen_lt hq ((continuous_const (y:=r)).mul hw)).eventually_mem
      (show (s,G) ∈ {p : T × EndSpace M | Q p.1 p.2 < r*W p.1 p.2} from
        (div_lt_iff₀ (hr _ (hn _ hG) hG.2)).mp ha)).and
      ((isOpen_lt hw ((continuous_const (y:=r)).mul hq)).eventually_mem
        (show (s,G) ∈ {p : T × EndSpace M | W p.1 p.2 < r*Q p.1 p.2} from
          (div_lt_iff₀ (hp _ (hn _ hG) hG.2)).mp hb))
  refine ⟨r,by unfold r; positivity,he.mono ?_⟩
  intro t ht G hg
  by_cases hz : G=0
  · have hzQ : Q t 0=0 := by simpa using hQ t 0 0
    have hzW : W t 0=0 := by simpa using hW t 0 0
    simp [hz,hzQ,hzW]
  let b := (‖G‖:ℂ)⁻¹
  have h₀ := norm_pos_iff.mpr hz
  have he' : ‖b‖=‖G‖⁻¹ := by simp [b]
  have hb : b • G ∈ K := by
    refine ⟨?_,by rw [Set.mem_ofPred_eq,trace_smul,hg,smul_zero]⟩
    rw [mem_sphere,dist_zero_right,norm_smul,he',inv_mul_cancel₀ h₀.ne']
  have h₁ := ht _ hb
  simp only [hQ,hW] at h₁
  have h₂ : 0 < ‖b‖^2 := by rw [he'];positivity
  exact ⟨le_of_mul_le_mul_left (h₁.1.le.trans_eq (by ring)) h₂,
    le_of_mul_le_mul_left (h₁.2.le.trans_eq (by ring)) h₂⟩

end XXZ.Step61.Site.Fusion.Spin
end

/-! The auxiliary estimate in (14), before re-indexing the sum
over pairs of physical words. -/
noncomputable section
open Complex Matrix Finset Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Fusion.Spin.MetricForm.Line
variable {M : ℕ} {b : Bool} {T : Type} [TopologicalSpace T] {α u v : T → ℝ}

theorem family_bound (η v : T → ℂ) (Q : T → EndSpace (M+1) → ℝ) (s : T)
    (hη : Continuous η) (hrg : ∀ t, Regular (M+1) (η t))
    (hi : ∀ t, (η t).re=0) (hne : ∀ t, (v t).re ≠ 0) (hc : ∀ t, Conservation (η t) (v t) (Q t))
    (hq : Continuous (fun p : T × EndSpace (M+1) => Q p.1 p.2))
    (hQ : ∀ t (c : ℂ) G, Q t (c • G)=‖c‖^2*Q t G)
    (hp : ∀ G, 0≤Q s G)
    (hb : ∃ r : ℝ, 0≤r ∧ r<1 ∧ ∀ᶠ t in 𝓝 s, ∀ G : EndSpace (M+1), G.trace=0 →
        paths (η t) (v t) (Q t) (3*(M+1)) G ≤
        r*(factor (M+1) (η t) (v t)^(3*(M+1))*Q t G)) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ᶠ t in 𝓝 s, ∀ k (F : After (M+1)),
      physicalSum M (η t) (v t) k F ≤ C * r^(k/(3*(M+1))) *
        factor (M+1) (η t) (v t)^k * sqNorm F := by
  obtain ⟨r,hr,hr',he⟩ := hb
  obtain ⟨C,hC,hf⟩ := compare_near (s:=s) (M:=M+1) (Q:=Q) (W:=fun t => readNorm (η t)) hq
    (readNorm_continuous hη hrg) hQ (fun t => readNorm_smul (η t))
    (fun _ hg _ => (hc s).positive (hrg s) (hi s) (hne s) hp hg)
    (fun _ hg ht => readNorm_positive (hrg s) hg ht)
  refine ⟨C^2,r,sq_nonneg _,hr,hr',(he.and hf).mono ?_⟩
  rintro z ⟨h₁,h₂⟩ k F
  exact physicalSum_bound (hrg z) (hi z) (hne z) (hc z)
    hr hC h₁ (fun G hg => (h₂ G hg).2) (fun G hg => (h₂ G hg).1) k F

set_option maxHeartbeats 700000 in
theorem physical_bound (ha : Continuous α) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ z, Valid (M+1) b (α z) (v z)) (hx : ∀ z, u z ≠ 0) (s : T) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ᶠ z in 𝓝 s, ∀ k (F : After (M+1)),
      physicalSum M (anisotropy (α z)) (point (M+1) b (α z) (u z) (v z)) k F ≤
        C * r^(k/(3*(M+1))) * factor (M+1) (anisotropy (α z))
          (point (M+1) b (α z) (u z) (v z)) ^ k * sqNorm F := by
  have hs := strip ha hu hv h hx
  exact family_bound (M:=M) (fun z => anisotropy (α z))
    (fun z => point (M+1) b (α z) (u z) (v z))
    (fun z => value (M+1) b (α z) (u z) (v z)) s hs.angle hs.regular hs.pure hs.first_ne
    hs.identity hs.continuous
    (fun z => form_smul (density (M+1) b (α z))
      (Exchange.matrix (M+1) (M+1) (anisotropy (α z))
      (point (M+1) b (α z) (u z) (v z)-point (M+1) b (α z) (u z) (-(v z)))))
    (nonnegative (h s) (hx s)) (contraction ha hu hv h hx s)

end XXZ.Step61.Site.Fusion.Spin.MetricForm.Line
end

/-! Step 69 §5 (14). Expand the ordered pass in the physical
spin basis. Exactly one intermediate spin word connects the two
local matrices in each summand. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step61.Site.Fusion.Spin
open Exchange
namespace Pass
variable {M N n : ℕ}

abbrev Bits (n : ℕ) := Fin n → Bool

def block (M : ℕ) (η v : ℂ) (a b : Bool) : EndSpace M :=
  Matrix.of fun i j => L M η v (i,a) (j,b)

def single (M : ℕ) (η v : ℂ) (x y : Bits n) : EndSpace M :=
  (List.ofFn (fun i : Fin n => block M η v (x i) (y i))).reverse.prod

theorem single_cons (M : ℕ) (η v : ℂ) (x y : Bits n) (a b : Bool) :
    single M η v (Fin.cons a x : Bits (n+1)) (Fin.cons b y) =
      single M η v x y * block M η v a b := by
  simp [single,List.ofFn_succ]

def pair (A : EndSpace M) (B : EndSpace N) : PairMatrix M N :=
  Matrix.of fun i j => A i.1 j.1 * B i.2 j.2

theorem pair_mul (A B : EndSpace M) (C D : EndSpace N) :
    pair (A*B) (C*D) = pair A C * pair B D := by
  ext i j
  simp only [pair,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_mul,
    Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem pair_one (M N : ℕ) : pair (1:EndSpace M) (1:EndSpace N) = 1 := by
  ext i j
  simp only [pair,Matrix.of_apply,Matrix.one_apply,Prod.ext_iff]
  split_ifs <;> simp_all

def two (M N : ℕ) (η v : ℂ) (a b : Bool) : PairMatrix M N :=
  ∑ c : Bool, pair (block M η (v+η) a c) (block N η v c b)

theorem two_apply (η v : ℂ) (F : Pairs M N) (a b : Bool) :
    two M N η v a b *ᵥ F = coupled M N η v F a b := by
  funext q
  simp only [two,Matrix.mulVec,dotProduct,Matrix.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [pair,block,Matrix.of_apply,Finset.mul_sum,mul_assoc]

def combined (M N : ℕ) (η v : ℂ) (x y : Bits n) : PairMatrix M N :=
  ∑ z : Bits n, pair (single M η (v+η) x z) (single N η v z y)

theorem combined_zero (M N : ℕ) (η v : ℂ) (x y : Bits 0) :
    combined M N η v x y = 1 := by
  simp [combined,single,pair_one]

theorem combined_cons (M N : ℕ) (η v : ℂ) (x y : Bits n) (a b : Bool) :
    combined M N η v (Fin.cons a x : Bits (n+1)) (Fin.cons b y) =
      combined M N η v x y * two M N η v a b := by
  rw [combined,←Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),Fintype.sum_prod_type,
    combined,two,Finset.mul_sum]
  simp only [Fin.consEquiv_apply,single_cons,pair_mul,Finset.sum_mul]

theorem combined_step (M N : ℕ) (η v : ℂ) (x y : Bits n) (a b : Bool) (F : Pairs M N) :
    combined M N η v (Fin.cons a x : Bits (n+1)) (Fin.cons b y) *ᵥ F =
      combined M N η v x y *ᵥ coupled M N η v F a b := by
  rw [combined_cons,←mulVec_mulVec,two_apply]

theorem combined_sum (M n : ℕ) (η v : ℂ) (F : After (M+1)) :
    (∑ x : Bits n, ∑ y : Bits n, sqNorm (M:=M+1) (combined M (M+2) η v x y *ᵥ F)) =
      physicalSum M η v n F := by
  induction n generalizing F with
  | zero => simp [combined_zero,physicalSum]
  | succ n ih =>
    rw [←Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),Fintype.sum_prod_type,
      physicalSum,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    have he (x : Bits n) :
        (∑ y : Bits (n+1), sqNorm (M:=M+1)
          (combined M (M+2) η v (Fin.cons a x) y *ᵥ F)) =
        ∑ b : Bool, ∑ y : Bits n, sqNorm (M:=M+1)
          (combined M (M+2) η v x y *ᵥ coupled M (M+2) η v F a b) := by
      rw [←Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Bool),Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply,combined_step]
    simp only [Fin.consEquiv_apply,he]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => ih _

theorem entry_sum_le (M n : ℕ) (η v : ℂ) (p q : Fin (M+1) × Fin (M+3)) :
    (∑ x : Bits n, ∑ y : Bits n, ‖combined M (M+2) η v x y p q‖^2) ≤
      physicalSum M η v n (Pi.single q 1) := by
  rw [←combined_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  simp only [sqNorm,Matrix.mulVec_single_one]
  exact single_le_sum (f:=fun j => ‖combined M (M+2) η v x y j q‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ p)

end Pass
end XXZ.Step61.Site.Fusion.Spin
end



