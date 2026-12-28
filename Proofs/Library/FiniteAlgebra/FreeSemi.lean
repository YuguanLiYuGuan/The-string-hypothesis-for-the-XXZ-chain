import XXZ.PhaseThreeFreeRank
section
-- PhaseThreeFreeSemiProjection

/-! Step 60, free point §4. For an individual node, semisimplicity
at zero gives a projection onto the kernel along the range.
The projections need not be the same for different nodes.
The interpolation argument of FcRank.fc_interpolate works for
arbitrary finite lists of distinct joint values. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Compression

variable {ι α β : Type} [Fintype ι] [DecidableEq ι]

def AtZero (A : Matrix ι ι ℂ) := ∀ x, A *ᵥ (A *ᵥ x) = 0 → A *ᵥ x = 0

theorem AtZero.projection {A : Matrix ι ι ℂ} (h : AtZero A) :
    ∃ L : Matrix ι ι ℂ, L * A = 0 ∧ ∀ v, A *ᵥ v = 0 → L *ᵥ v = v := by
  let f := A.mulVecLin
  have hdis : Disjoint (LinearMap.ker f) (LinearMap.range f) := by
    apply Submodule.disjoint_def.mpr
    rintro _ hx ⟨x,rfl⟩
    exact h x hx
  have hc : IsCompl (LinearMap.ker f) (LinearMap.range f) :=
    (Submodule.isCompl_iff_disjoint _ _ (by
      rw [add_comm,LinearMap.finrank_range_add_finrank_ker])).mpr hdis
  refine ⟨LinearMap.toMatrix' ((LinearMap.ker f).projection (LinearMap.range f) hc),?_,?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro j
    rw [←Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,Matrix.zero_mulVec]
    exact Submodule.projection_apply_of_mem_right hc ⟨_,rfl⟩
  intro v hv
  rw [LinearMap.toMatrix'_mulVec]
  exact Submodule.projection_apply_of_mem_left hc hv

variable [Fintype β]

private theorem interpolate [DecidableEq β] (B : α → Matrix ι ι ℂ)
    (r : β → ι → ℂ) (b : β → α → ℂ)
    (hb : Function.Injective b) (he : ∀ i j, B j *ᵥ r i = b i j • r i)
    (i : β) : ∃ p : Matrix ι ι ℂ, ∀ j : β, (p *ᵥ r j) = if i = j then r j else 0 := by
  suffices h : ∀ S : Finset β, i ∉ S → ∃ p : Matrix ι ι ℂ, p *ᵥ r i = r i ∧
      ∀ j ∈ S, p *ᵥ r j = 0 by
    obtain ⟨p,hp,hz⟩ := h (Finset.univ.erase i) (by simp)
    refine ⟨p, fun j => ?_⟩
    by_cases hij : i = j
    · subst j; simpa using hp
    · simpa [hij] using hz j (by simp [Ne.symm hij])
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨1, by simp, by simp⟩
  | @insert j S _ ih =>
    intro hn
    obtain ⟨hij,hS⟩ := not_or.mp (by simpa only [Finset.mem_insert] using hn)
    obtain ⟨p,hp,hz⟩ := ih hS
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (mt (@hb i j) hij)
    let q := (b i k - b j k)⁻¹ • (B k - b j k • (1 : Matrix ι ι ℂ))

    refine ⟨p * q, ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec]
      unfold q
      rw [smul_mulVec, sub_mulVec, he, smul_mulVec, one_mulVec, ← sub_smul,
        inv_smul_smul₀ (sub_ne_zero.mpr hk), hp]
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | h
      · unfold q
        rw [← Matrix.mulVec_mulVec]
        rw [smul_mulVec, sub_mulVec, he, smul_mulVec, one_mulVec, sub_self,
          smul_zero, mulVec_zero]
      · have hk := hz l h
        unfold q
        rw [← Matrix.mulVec_mulVec, smul_mulVec, sub_mulVec, he, smul_mulVec, one_mulVec,
          ← sub_smul, mulVec_smul, mulVec_smul, hk, smul_zero, smul_zero]

theorem independent (B : α → Matrix ι ι ℂ)
    (r : β → ι → ℂ) (b : β → α → ℂ) (hr : ∀ i, r i ≠ 0)
    (hb : Function.Injective b) (he : ∀ i j, B j *ᵥ r i = b i j • r i) :
    LinearIndependent ℂ r := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨p,hp⟩ := interpolate B r b hb he i
  have h := congrArg (fun a => p *ᵥ a) hc
  simp only [mulVec_sum,mulVec_smul,mulVec_zero,hp] at h
  simpa [smul_ite,smul_eq_zero,hr i] using h

end XXZ.Step60.Free.Compression
end
end
section
-- PhaseThreeFreeSemiJoint

/-! The limit vector lies in the common kernel and is a joint
eigenvector of the derivatives projected separately at each node.
This reuses the physical normalization of Physical.State.joint. -/
noncomputable section
open Matrix Polynomial Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Physical.State
open Step33 Step37
variable {n : ℕ} {J : Finset (Fin n)} {θ : FcSite n} {paths : Fin n → Path}
  {probe : Path} {D P : ℂ[X]} (S : State J θ paths probe D P)

theorem projected (L : Fin n → FcMat n)
    (hd : D.eval (probe.V 0) ≠ 0) (hn : ∀ j ∈ J, D.eval ((paths j).V 0) ≠ 0)
    (ht : ∀ j ∈ J, (paths j).total θ 0 = 0)
    (hl : ∀ j ∈ J, L j * (paths j).transfer θ 0 = 0 ∧
      ∀ v, (paths j).transfer θ 0 *ᵥ v = 0 → L j *ᵥ v = v) :
    ∃ v : Word n → ℂ, v ≠ 0 ∧ probe.defect θ D *ᵥ v = 0 ∧
      ∀ j ∈ J, (paths j).transfer θ 0 *ᵥ v = 0 ∧
       (L j * deriv ((paths j).transfer θ) 0) *ᵥ v = deriv ((paths j).eigen θ S.q) 0 • v := by
  let K (z : ℂ) := probe.transfer θ z - probe.eigen θ S.q z • (1 : FcMat n)
  have hK : K 0 = probe.defect θ D := by
    unfold K
    rw [Path.defect,probe.eigen_base θ S.initial S.probe_ne]
  have hp := S.main_ne hd S.probe_ne
  have hk : ContinuousAt K 0 := (probe.transfer_analytic θ).continuousAt.sub
    ((probe.eigen_diff θ S.q S.degree S.coeff hp).continuousAt.smul continuousAt_const)
  have hj (j) (h : j ∈ J) := S.main_ne (hn j h) (S.nonzero j h)
  have hs : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∃ v : Word n → ℂ, v ≠ 0 ∧ K z *ᵥ v = 0 ∧
      ∀ j ∈ J, (paths j).transfer θ z *ᵥ v = (paths j).eigen θ S.q z • v := by
    filter_upwards [S.physical,
      (probe.acts_normalized θ S.q S.degree S.coeff hp).filter_mono nhdsWithin_le_nhds,
      (J.eventually_all.mpr fun j h =>
        (paths j).acts_normalized θ S.q S.degree S.coeff (hj j h)).filter_mono
          nhdsWithin_le_nhds] with z hz hp' hj'
    obtain ⟨v,hv,hp'',hj''⟩ := hz
    refine ⟨v,hv,?_,fun j h => hj' j h v (hj'' j h)⟩
    unfold K
    rw [sub_mulVec,smul_mulVec,one_mulVec,hp' v hp'',sub_self]
  obtain ⟨x,w,v,hx,hw,hv,hkv,hjoint⟩ := Compression.vector_subseq J
    (T:=fun j => (paths j).transfer θ) (e:=fun j => (paths j).eigen θ S.q) hk hs
  rw [hK] at hkv
  refine ⟨v,hv,hkv,fun j h => ?_⟩
  have hT := ((paths j).transfer_analytic θ).differentiableAt.hasDerivAt
  have he := ((paths j).eigen_diff θ S.q S.degree S.coeff (hj j h)).hasDerivAt
  have hz : (paths j).eigen θ S.q 0 = 0 := by
    rw [Path.eigen_base _ _ S.initial (S.nonzero j h),ht j h,zero_mul,zero_div]
  have h₀ : (paths j).transfer θ 0 *ᵥ v = 0 := by
    have hx' := hx.mono_right nhdsWithin_le_nhds
    have ha := Compression.tendsto_vec (hT.continuousAt.tendsto.comp hx') hw
    have hb := (he.continuousAt.tendsto.comp hx').smul hw
    have e := tendsto_nhds_unique ha (hb.congr'
      (Eventually.of_forall fun k => (hjoint k j h).symm))
    rwa [hz,zero_smul] at e
  refine ⟨h₀,?_⟩
  rw [←mulVec_mulVec]
  exact (Compression.rate (L j) hx hw hT he (hl j h).1 hz
    (fun k => hjoint k j h)).trans (by rw [(hl j h).2 _ h₀])

end XXZ.Step60.Free.Physical.State
end
end
section
-- PhaseThreeFreeSemiCount

/-! For generic data in (4), each of the binomially many pairs
gives a nonzero vector at X=0. The projected derivatives recover its
full joint label, hence these vectors are linearly independent. -/
noncomputable section
open Matrix Polynomial Filter Lagrange
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Compression
open Step33 Step34 Step37 Step37.WeightedMap Step61.Auxiliary
open XXZ.Step60.Free.ODE Recovery Physical

variable {n b : ℕ}

def Full (b : ℕ) (u : Domain b) :=
  Nonempty (Size b ≃ {z : Domain b // ∀ i, MvPolynomial.eval z (@center b b i) = u i})

theorem full_generic (b : ℕ) : FcPairing.imposed (Full b) := by
  have h : General (@center b b) ((2*b).choose b) := by
    rw [two_mul]
    exact (center_general (p:=b) le_rfl).2
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp,fun x hx => (he x hx).1⟩

def Many (b : ℕ) (J : Finset (Fin n)) (K : FcMat n) (T : Fin n → FcMat n) :=
  ∃ W : Submodule ℂ (Word n → ℂ), Fintype.card (Size b) ≤ Module.finrank ℂ W ∧
    (∀ v ∈ W, K *ᵥ v = 0) ∧ ∀ j ∈ J, ∀ v ∈ W, T j *ᵥ v = 0

theorem from_slopes (J : Finset (Fin n)) (K : FcMat n)
    (T A : Fin n → FcMat n) (x : Fin n → ℂ)
    (hc : J.card = 2*b) (hi : Function.Injective x) (hn : ∀ j, x j ≠ 0)
    (hf : Full b (low b (nodal J x)))
    (hs : ∀ P R, Pair (nodal J x) P R →
      ∃ v : Word n → ℂ, v ≠ 0 ∧ K *ᵥ v = 0 ∧ ∀ j ∈ J, T j *ᵥ v = 0 ∧
        A j *ᵥ v = slopeValue (nodal J x) P R (x j) • v) :
    Many b J K T := by
  obtain ⟨E,hE⟩ := uniform hc
  obtain ⟨e⟩ := hf
  let z (i : Size b) := (e i).val
  have hz (i) : evaluate (@center b b) (z i) = low b (nodal J x) := funext (e i).property
  have hp (i) := of_center hc (hz i)
  choose v hv hk he using fun i => hs _ _ (hp i)
  have hI : LinearIndependent ℂ v := by
    refine independent (fun j => (E j).matrix (observations J x A))
      v z hv (fun _ _ h => e.injective (Subtype.ext h)) ?_
    intro i j
    have h := expression_values (E j) (observation_values _ (hp i) hi hn A _ (fun k h => (he i k h).2))
    rw [hE _ _ _ (hp i),coord_eq] at h
    exact h
  let W := Submodule.span ℂ (Set.range v)
  have kill (B : FcMat n) (hB : ∀ i, B *ᵥ v i = 0) : ∀ w ∈ W, B *ᵥ w = 0 := by
    have h : W ≤ LinearMap.ker B.mulVecLin := Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact hB i)
    exact fun _ hw => h hw
  exact ⟨W,(finrank_span_eq_card hI).symm.le,kill _ hk,fun j hj => kill _ (fun i => (he i j hj).1)⟩

set_option maxHeartbeats 700000 in
theorem from_states (J : Finset (Fin n)) (θ : FcSite n) (paths : Fin n → Path)
    (probe : Path) (D : ℂ[X]) (hc : J.card = 2*b)
    (hi : Function.Injective (fun j => (paths j).V 0 ^ 2))
    (hn : ∀ j, (paths j).V 0 ≠ 0)
    (hd : D.eval (probe.V 0) ≠ 0)
    (hu : ∀ j ∈ J, (paths j).A θ 0 ≠ 0 ∧ D.eval ((paths j).V 0) ≠ 0 ∧
      D.eval (-(paths j).V 0) ≠ 0)
    (ht : ∀ j ∈ J, (paths j).total θ 0 = 0)
    (hf : Full b (low b (nodal J (fun j => (paths j).V 0 ^ 2))))
    (hs : ∀ P R, Pair (nodal J (fun j => (paths j).V 0 ^ 2)) P R →
      Nonempty (State J θ paths probe D P))
    (h₀ : ∀ j ∈ J, AtZero ((paths j).transfer θ 0)) :
    Many b J (probe.defect θ D) (fun j => (paths j).transfer θ 0) := by
  have hL (j : Fin n) : ∃ L : FcMat n, j ∈ J → L * (paths j).transfer θ 0 = 0 ∧
      ∀ v, (paths j).transfer θ 0 *ᵥ v = 0 → L *ᵥ v = v := by
    by_cases h : j ∈ J
    · obtain ⟨L,hL⟩ := (h₀ j h).projection
      exact ⟨L,fun _ => hL⟩
    exact ⟨0,fun hj => False.elim (h hj)⟩
  choose L hl using hL
  let A := fun j => normalSlope ((paths j).V 0) ((paths j).T 0) ((paths j).A θ 0)
    (deriv ((paths j).total θ) 0) (D.eval ((paths j).V 0)) (D.eval (-(paths j).V 0))
    ((derivative D).eval (-(paths j).V 0)) (L j * deriv ((paths j).transfer θ) 0)
  refine from_slopes J _ _ A (fun j => (paths j).V 0 ^ 2) hc hi
    (fun j => pow_ne_zero _ (hn j)) hf ?_
  intro P R hp
  obtain ⟨S⟩ := hs _ _ hp
  have hP (j) (hj : j ∈ J) := (hu j hj).2.1
  obtain ⟨v,hv,hk,he⟩ := S.projected L hd hP ht hl
  refine ⟨v,hv,hk,fun j hj => ⟨(he j hj).1,?_⟩⟩
  obtain ⟨ha,hp',hm⟩ := hu j hj
  have hb := (paths j).branch θ S.q S.degree S.coeff S.initial
    (S.main_ne hp' (S.nonzero j hj)) (ht j hj)
  have hr := regular_formula hb hp (pow_ne_zero 2 (hn j)) (eval_nodal_at_node hj)
    (ODE.simple hi hj) (S.nonzero j hj) hp' hm
  exact normalSlope_value (hn j) (paths j).nonzero_T ha hp' hm hr (he j hj).2

end XXZ.Step60.Free.Compression
end
end
section
-- PhaseThreeFreeSemiArc

/-! On a generic ray, semisimplicity at zero for each free node
suffices. Different directions avoid the same finite list of bad
polynomials. The zero-anisotropy transfers require no information
about how their spectra split off X=0. -/
noncomputable section
open Matrix Polynomial Filter Lagrange
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.FreeFrame.Motion
open Step33 Step34 Step37 Physical XXZ.Step60.Free.ODE Recovery
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  {M : F.Motion i q} {a : F.Params i} {hn : 0 < n} {ζ : ℂ}

namespace Arc
variable (H : M.Arc a hn ζ)

def AdmissibleLine (F : FreeFrame p) (i : Word n) (q : Probe p) (a : F.Params i) : Prop :=
  OnCurve F i q a ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), Compression.Full (F.doublesCount i) (along a t)

theorem line (F : FreeFrame p) (i : Word n) (q : Probe p) :
    ∃ P : MvPolynomial (Step61.Auxiliary.Idx (F.doublesCount i) (F.doublesCount i)) ℂ,
      P ≠ 0 ∧ ∀ a : F.Params i, (∀ᶠ t in 𝓝[≠] (0:ℂ), MvPolynomial.eval (along a t) P ≠ 0) →
        AdmissibleLine F i q a := by
  obtain ⟨P,hP,hg⟩ := (generic F i q).and (Compression.full_generic (F.doublesCount i))
  exact ⟨P,hP,fun _ h => ⟨h.mono fun _ ht => (hg _ ht).1,h.mono fun _ ht => (hg _ ht).2⟩⟩

theorem count (hg : AdmissibleLine F i q a) : ∀ᶠ t in 𝓝[≠] (0:ℂ),
    (∀ j ∈ F.freeSet i, Compression.AtZero (H.T t j)) → H.Large t := by
  have ht := H.analytic.continuousAt.tendsto
  rw [H.zero] at ht
  have hs := ht.eventually (Paired.near_zero n q.path.nz)
  filter_upwards [hg.1,hg.2,H.compatible.filter_mono nhdsWithin_le_nhds,
    H.units.filter_mono nhdsWithin_le_nhds, H.total.filter_mono nhdsWithin_le_nhds,
    hs.filter_mono nhdsWithin_le_nhds,((along_limit hn a).eventually M.nearby).filter_mono
      nhdsWithin_le_nhds] with t h hf he hd h₀ hθ hx hsemi
  obtain ⟨g,hg'⟩ := he
  rw [←hg'.coordinates] at hf
  refine Compression.from_states (F.freeSet i) (H.θ t) (M.path (along a t))
    q.path (F.singlePoly i) (card_freePairs p (F.σ i)) hx.1 hx.2
    (q.fixed.nodal_ne p _) hd (fun j _ => h₀ j) hf ?_ hsemi
  intro P R hp
  have hd : (nodal (F.freeSet i) (M.x (along a t))).degree = ↑(2*F.doublesCount i) := by
    rw [degree_nodal,freeSet,card_freePairs];rfl
  have ha := h.2 _ P R hd hg'.coordinates hp
  obtain ⟨V⟩ := h.1 g _ _ _ _ hg' P R hp
  have hu (j) (hj : j ∈ F.freeSet i) : P.eval (M.x (along a t) j) ≠ 0 :=
    hp.node_ne ha (pow_ne_zero 2 (hx.2 j)) (eval_nodal_at_node hj) (ODE.simple hx.1 hj)
  exact ⟨V.state hθ (fun _ _ => M.η _ _) ha.1 hu⟩

theorem frame_of_semisimple (hζ : IsPrimitiveRoot ζ (2*(2*n))) (hg : AdmissibleLine F i q a)
    (h : ∃ᶠ t in 𝓝[≠] (0:ℂ), ∀ j ∈ F.freeSet i, Compression.AtZero (H.T t j)) :
    Nonempty H.Frame := by
  obtain ⟨B⟩ := H.bases ((h.and_eventually (H.count hg)).mono fun _ ht => ht.2 ht.1)
  exact B.frame hζ

end Arc

def Semisimple (M : F.Motion i q) (hn : 0<n) := ∀ a : F.Params i, Arc.AdmissibleLine F i q a →
    ∃ (ζ : ℂ) (_ : IsPrimitiveRoot ζ (2*(2*n))) (H : M.Arc a hn ζ),
      ∃ᶠ t in 𝓝[≠] (0:ℂ), ∀ j ∈ F.freeSet i, Compression.AtZero (H.T t j)

theorem Semisimple.pair (h : M.Semisimple hn) :
    ODE.MatrixFamily (F.doublesCount i) (F.nodePoly i) ∧ Nonempty (F.GeneralSites i) := by
  obtain ⟨P,hP,hg⟩ := Arc.line F i q
  constructor
  · apply realize_arcs (card_freePairs p (F.σ i)) (squared p) (Arc.initial F i)
      (F.base i) (2*(2*n)) (fun j _ => Arc.diagonal j) hP
    intro a ha
    obtain ⟨ζ,hζ,H,hH⟩ := h a (hg a ha)
    obtain ⟨A⟩ := H.frame_of_semisimple hζ (hg a ha) hH
    exact ⟨A.slopes hζ (hg a ha).1,rfl⟩
  obtain ⟨a,ha⟩ := (line_avoid (F.base i) (2*(2*n)) hP).nonempty
  obtain ⟨ζ,hζ,H,hH⟩ := h a (hg a ha)
  obtain ⟨A⟩ := H.frame_of_semisimple hζ (hg a ha) hH
  exact A.generalSites (hg a ha).1

end XXZ.Step60.Free.FreeFrame.Motion
end
end
section
-- PhaseThreeFreeSemiFinal

/-! Conditional reduction to semisimplicity at the free nodes.
The condition here is only required at points accumulating at
zero on each specified curve. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free
open Step33 Step34 Step37

def SemisimpleAt (n : ℕ) : Prop :=
  ∃ (Y : MovingFamily n) (hn : 0 < n), ∀ i, 0 < Y.F.doublesCount i → (Y.M i).Semisimple hn

theorem SemisimpleAt.groups {n : ℕ} (h : SemisimpleAt n) : GroupsAt n := by
  obtain ⟨Y,hn,h⟩ := h
  have he (i) : ODE.MatrixFamily (Y.F.doublesCount i) (Y.F.nodePoly i) ∧
      Nonempty (Y.F.GeneralSites i) := by
    rcases Nat.eq_zero_or_pos (Y.F.doublesCount i) with hz|hp
    · have hv := (Y.M i).framed_of_empty hn hz
      exact ⟨hv.matrices,hv.sites⟩
    exact (h i hp).pair
  exact ⟨Y.p,Y.F,fun i => (he i).1,fun i => (he i).2⟩

theorem semisimple_testProducts (h : ∀ᶠ n in atTop, SemisimpleAt n) : TestProducts :=
  groups_testProducts (h.mono fun _ hn => hn.groups)

end XXZ.Step60.Free
end
end
