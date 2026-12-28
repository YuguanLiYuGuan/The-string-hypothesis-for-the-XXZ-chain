import XXZ.PhaseThreeFreeJets
section
-- PhaseThreeFreeArcLift

/-! Step 60, free point §§2–4. Reuse the homogeneous auxiliary
kernel estimate and the generic lift on each ordered curve.
No assumption on the multiplicity of the perturbed eigenvalue
of the auxiliary transfer is made. -/
noncomputable section
open Matrix Polynomial Filter Lagrange Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.FreeFrame.Motion.Arc
open Step33 Step34 Step37 Physical XXZ.Step60.Free.ODE Recovery
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  {M : F.Motion i q} {a : F.Params i} {hn : 0 < n} {ζ : ℂ}
  (H : M.Arc a hn ζ)

theorem compatible :
    ∀ᶠ t in 𝓝 (0:ℂ), ∃ g : Lifting.Nodes n, Lifting.Conditions g (F.freeSet i) (H.θ t)
      (F.doublesCount i) (along a t) (squared p) (F.singlePoly i)
        (nodal (F.freeSet i) (M.x (along a t))) := by
  filter_upwards [H.units,H.total,(along_limit hn a).eventually M.nearby,
    (along_limit hn a).eventually M.coordinates] with t h he h' hc
  let u := along a t
  have hs (j) (hj : j ∉ F.freeSet i) : M.x u j = squared p j := by
    change (M.v u (mode p j)).V 0 ^ 2 = squared p j
    rw [M.constant (mode p j) (by rw [mode,pair_pairOf_apply];exact hj),M.at_base]
    rfl
  have aux (j : Fin n) : ∃ w : ℂ, w^2 = M.x u j ∧
      (j ∉ F.freeSet i → (F.singlePoly i).eval w = 0 ∧ (F.singlePoly i).eval (-w) ≠ 0) ∧
      (j ∈ F.freeSet i → (F.singlePoly i).eval w ≠ 0 ∧ (F.singlePoly i).eval (-w) ≠ 0) := by
    by_cases hj : j ∈ F.freeSet i
    · exact ⟨M.w u j,rfl,fun hn => (hn hj).elim,fun _ => (h j hj).2⟩
    rw [hs j hj]
    obtain ⟨w,hw,hz⟩ := F.sign_exists i j hj
    exact ⟨w,hw,fun _ => hz,fun hn => (hj hn).elim⟩
  choose w hw hz hx using aux
  have hx' : (fun j => w j ^ 2) = M.x u := funext hw
  let g : Lifting.Nodes n := ⟨w,M.t u,
    fun j hv => pow_ne_zero 2 (h'.2 j) ((hw j).symm.trans (by rw [hv];norm_num)),
    fun j => (M.path u j).nonzero_T,fun j => (hw j).trans (M.path u j).rel,
    by rw [hx'];exact h'.1⟩
  have hg : g.x = M.x u := hx'
  refine ⟨g,?_,card_freePairs p (F.σ i),nodal_monic,?_,hc,?_,hx,?_⟩
  · rw [singlePoly,natDegree_nodal]
    exact card_decomp p (F.σ i)
  · rw [hg]
  · intro j hj
    exact ⟨(hz j hj).1,(hz j hj).2,(hw j).trans (hs j hj)⟩
  exact funext fun j => ((M.path u j).zero_total (H.θ t)).mpr (he j)

def Generic (F : FreeFrame p) (i : Word n) (q : Probe p) (u : F.Params i) :=
  Lifting.AllLifts (F.doublesCount i) (squared p) u ∧
    ∀ f P R : ℂ[X], f.degree = ↑(2*(F.doublesCount i)) →
      low (F.doublesCount i) f = u → Pair f P R → Admissible (q.path.V 0 ^ 2) P

theorem generic (F : FreeFrame p) (i : Word n) (q : Probe p) :
    FcPairing.imposed (Generic F i q) :=
  (Lifting.generic_lift _ _).and (generic_nodes _ _)

def OnCurve (F : FreeFrame p) (i : Word n) (q : Probe p) (a : F.Params i) :=
  ∀ᶠ t in 𝓝[≠] (0:ℂ), Generic F i q (along a t)

namespace Frame
variable {H} (A : H.Frame)

def Good (t : ℂ) : Prop :=
    ∀ P R, ODE.Pair (nodal (F.freeSet i) (M.x (along a t))) P R →
      ∃ (L : Fin n → ℂ) (v : F.Row i → ℂ), v ≠ 0 ∧
        ∀ j ∈ F.freeSet i, H.compressed A.L t j *ᵥ v = L j • v ∧
          P.eval (M.x (along a t) j) ≠ 0 ∧
          Nonempty (Baxter.Branch (F.singlePoly i) P
            (M.w (along a t) j) (M.t (along a t) j) (H.main t j) (H.slope t j) (L j))

theorem good (hg : OnCurve F i q a) : ∀ᶠ t in 𝓝[≠] (0:ℂ), A.Good t := by
  have ht := H.analytic.continuousAt.tendsto
  rw [H.zero] at ht
  have hs := ht.eventually (Paired.near_zero n q.path.nz)
  filter_upwards [hg,H.compatible.filter_mono nhdsWithin_le_nhds,
    A.group.filter_mono nhdsWithin_le_nhds, hs.filter_mono nhdsWithin_le_nhds,
    ((along_limit hn a).eventually M.nearby).filter_mono nhdsWithin_le_nhds]
    with t h he hG hθ hx
  obtain ⟨g,hg'⟩ := he
  intro P R hp
  have hd : (nodal (F.freeSet i) (M.x (along a t))).degree = ↑(2*F.doublesCount i) := by
    rw [degree_nodal,freeSet,card_freePairs];rfl
  have ha := h.2 _ P R hd hg'.coordinates hp
  obtain ⟨V⟩ := h.1 g _ _ _ _ hg' P R hp
  have hu (j) (hj : j ∈ F.freeSet i) : P.eval (M.x (along a t) j) ≠ 0 :=
    hp.node_ne ha (pow_ne_zero 2 (hx.2 j)) (eval_nodal_at_node hj) (ODE.simple hx.1 hj)
  let S := V.state (probe := q.path) (paths := M.path (along a t)) (J := F.freeSet i)
    hθ (fun _ _ => M.η _ _) ha.1 hu
  obtain ⟨v,hv,he⟩ := (S.joint hG).2
  exact ⟨fun j => deriv ((M.path (along a t) j).eigen (H.θ t) S.q) 0,v,hv,
    fun j hj => ⟨he j hj,hu j hj,S.branch hG j hj⟩⟩

end Frame
end XXZ.Step60.Free.FreeFrame.Motion.Arc
end
end
section
-- PhaseThreeFreeArcSlopes

/-! The common direction-independent initial matrices are
obtained from the homogeneous ordered compressions by the same
affine change of slope as in §3, equation (5). -/
noncomputable section
open Matrix Polynomial Filter Lagrange Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.FreeFrame.Motion.Arc
open Step33 Step34 Step37 Physical XXZ.Step60.Free.ODE Recovery
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  {M : F.Motion i q} {a : F.Params i} {hn : 0 < n} {ζ : ℂ}
  {H : M.Arc a hn ζ}

def normalized (D : ℂ[X]) (w t y z : ℂ) (A : F.Ops i) :=
  normalSlope w t y z (D.eval w) (D.eval (-w)) ((derivative D).eval (-w)) A

def initial (F : FreeFrame p) (i : Word n) (j : Fin n) :=
  normalized (F:=F) (i:=i) (F.singlePoly i) (FreeFrame.root p j)
    (fixedT (sample p j)) (fixedA (sample p j)) (fixedVac n (sample p j)) (F.orderedCompression i j)

theorem diagonal (j : Fin n) (r s : F.Row i) (hrs : r ≠ s) : initial F i j r s = 0 := by
  apply normalSlope_diagonal hrs
  rw [orderedCompression,F.compression_diagonal,submatrix_apply,
    diagonal_apply_ne _ ((F.numberColumn i).symm.injective.ne hrs)]

theorem normalize_conjugate (D : ℂ[X]) (w t y z : ℂ) {A B U : F.Ops i} (h : B * U = U * A) :
    normalized (F:=F) (i:=i) D w t y z B * U =
    U * normalized (F:=F) (i:=i) D w t y z A := by
  simp only [normalized,normalSlope,smul_mul_assoc,mul_smul_comm,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_one,Matrix.one_mul,h]

namespace Frame
variable (A : H.Frame)

def ell (t : ℂ) (j : Fin n) := normalized (F:=F) (i:=i) (F.singlePoly i)
  (M.w (along a t) j) (M.t (along a t) j) (H.main t j) (H.slope t j) (H.compressed A.L t j)

theorem ell_zero (j : Fin n) : A.ell 0 j = initial F i j := by
  rw [ell,arg_zero M a hn,t_zero M a hn,H.main_zero,H.slope_zero,A.compressed_zero];rfl

set_option maxHeartbeats 1000000 in
theorem ell_analytic (j : Fin n) (hj : j ∈ F.freeSet i) :
    AnalyticAt ℂ (fun t => A.ell t j) 0 := by
  obtain ⟨hw,ht⟩ := arg_analytic M a hn j
  obtain ⟨ha,hs⟩ := H.scalar_analytic j
  have hp : AnalyticAt ℂ (fun t => (F.singlePoly i).eval (M.w (along a t) j)) 0 :=
    hw.aeval_polynomial (F.singlePoly i)
  have hq : AnalyticAt ℂ (fun t => (F.singlePoly i).eval (-M.w (along a t) j)) 0 :=
    hw.neg.aeval_polynomial (F.singlePoly i)
  have hr : AnalyticAt ℂ (fun t => (derivative (F.singlePoly i)).eval (-M.w (along a t) j)) 0 :=
    hw.neg.aeval_polynomial (derivative (F.singlePoly i))
  obtain ⟨na,_,nq⟩ := H.units.self_of_nhds j hj
  have nw := ((along_limit hn a).eventually M.nearby).self_of_nhds.2 j
  have nt := (M.path (along a 0) j).nonzero_T
  have h₁ := ((((analyticAt_const (v:=(4:ℂ))).mul ht).mul ha).mul hw).mul hq
  have h₂ := (hq.mul hs).add ((((analyticAt_const (v:=(2:ℂ))).mul ht).mul ha).mul hr)
  have hu : 4 * M.t (along a 0) j * H.main 0 j * M.w (along a 0) j *
      (F.singlePoly i).eval (-M.w (along a 0) j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nt) na) nw) nq
  exact (h₁.inv hu).smul ((h₂.smul analyticAt_const).sub (hp.smul (A.smooth j hj)))

theorem ell_conjugate (hζ : IsPrimitiveRoot ζ (2*(2*n))) :
    ∀ᶠ t in 𝓝 (0:ℂ), M.x (along a (ζ*t)) = M.x (along a t) ∧
      ∀ j ∈ F.freeSet i, A.ell (ζ*t) j * A.U t = A.U t * A.ell t j := by
  filter_upwards [A.conjugate,H.invariant hζ] with t ht hu
  have he : along a (ζ*t) = along a t := by rw [along,mul_pow,hζ.pow_eq_one,one_mul];rfl
  refine ⟨congrArg M.x he,fun j hj => ?_⟩
  rw [ell,ell,he,(hu j).1,(hu j).2]
  exact normalize_conjugate (F:=F) (i:=i) _ _ _ _ _ (ht j hj)

theorem acts (hg : OnCurve F i q a) : ∀ᶠ t in 𝓝[≠] (0:ℂ),
    low (F.doublesCount i) (nodal (F.freeSet i) (M.x (along a t))) = along a t ∧
    Acts (F.freeSet i) (M.x (along a t)) (A.ell t) := by
  filter_upwards [A.good hg,H.units.filter_mono nhdsWithin_le_nhds,
    ((along_limit hn a).eventually (M.coordinates.and M.nearby)).filter_mono
      nhdsWithin_le_nhds] with t h h₁ h₂
  obtain ⟨hc,hi,hn⟩ := h₂
  have nx (j) : M.x (along a t) j ≠ 0 := pow_ne_zero 2 (hn j)
  refine ⟨hc,hi,nx,fun P R hp => ?_⟩
  obtain ⟨L,v,hv,he⟩ := h P R hp
  refine ⟨v,hv,fun j hj => ?_⟩
  obtain ⟨hL,hz,⟨hb⟩⟩ := he j hj
  obtain ⟨na,np,nm⟩ := h₁ j hj
  have hr := regular_formula hb hp (nx j) (eval_nodal_at_node hj) (ODE.simple hi hj) hz np nm
  exact normalSlope_value (hn j) (M.path (along a t) j).nonzero_T na np nm hr hL

def slopes (hζ : IsPrimitiveRoot ζ (2*(2*n))) (hg : OnCurve F i q a) (A : H.Frame) :
    SlopeArc (F.freeSet i) (squared p) (initial F i) (F.base i) a where
  d := 2*(2*n)
  ζ := ζ
  U := A.U
  x := fun t => M.x (along a t)
  M := A.ell
  pos := by omega
  primitive := hζ
  analytic := A.analytic
  base := A.base
  origin := by rw [along_zero hn,M.base_sq]
  start := fun j _ => A.ell_zero j
  nodes := fun j => (arg_analytic M a hn j).1.pow 2
  smooth := A.ell_analytic
  conjugate := A.ell_conjugate hζ
  acts := A.acts hg

end Frame
end XXZ.Step60.Free.FreeFrame.Motion.Arc
end
end
section
-- PhaseThreeFreeArcSites

/-! Step 60, free point §§4–5. A single admissible direction
suffices to identify the limiting array. A dense set of directions
supplies the local inverse property at all homogeneous solutions. -/
noncomputable section
open Matrix Polynomial Filter Lagrange Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.FreeFrame.Motion
open Step33 Step34 Step37 Physical XXZ.Step60.Free.ODE Recovery
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  {M : F.Motion i q} {a : F.Params i} {hn : 0 < n} {ζ : ℂ}
  {H : M.Arc a hn ζ}

theorem fixed_nodal (M : F.Motion i q) (u : F.Params i) :
    nodal (F.singleSet i) (fun k => (M.v u k).V 0) = F.singlePoly i := by
  rw [singlePoly,nodal_eq,nodal_eq]
  refine prod_congr rfl fun k hk => ?_
  rw [M.constant k (pair_pairOf_singles p (F.σ i) hk) u,M.at_base]

namespace Arc.Frame

theorem generalSites (A : H.Frame) (hg : OnCurve F i q a) :
    Nonempty (F.GeneralSites i) := by
  have hs : (0:ℂ) ∈ closure {t | A.Good t} := mem_closure_of_tendsto
    (show Tendsto id (𝓝[≠] (0:ℂ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    (A.good hg)
  obtain ⟨c,hc,ht⟩ := mem_closure_iff_seq_limit.mp hs
  let e := F.numberColumn i
  let y := fun k j => (M.v (along a (c k)) j).V 0
  refine ⟨⟨y,fun k => M.t (along a (c k)),H.main ∘ c,H.slope ∘ c,
    fun k j => (H.compressed A.L (c k) j).submatrix e e,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j
    have h := (M.analytic_args j).2.continuousAt.tendsto.comp ((along_limit hn a).comp ht)
    rw [M.at_base] at h
    exact h
  · intro j _
    have h := (arg_analytic M a hn j).2.continuousAt.tendsto.comp ht
    rw [t_zero M a hn] at h
    exact h
  · intro j _
    have h := (H.scalar_analytic j).1.continuousAt.tendsto.comp ht
    rw [H.main_zero] at h
    exact h
  · intro j _
    have h := (H.scalar_analytic j).2.continuousAt.tendsto.comp ht
    rw [H.slope_zero] at h
    exact h
  · intro j hj
    have ha := (A.smooth j hj).continuousAt.tendsto.comp ht
    have hm : Continuous (fun A : F.Ops i => A.submatrix e e) :=
      continuous_matrix fun k l => continuous_id.matrix_elem (e k) (e l)
    have h := (hm.tendsto _).comp ha
    change Tendsto _ _ (𝓝 ((H.compressed A.L 0 j).submatrix e e)) at h
    rw [A.compressed_zero,orderedCompression,submatrix_submatrix,
      show (F.numberColumn i).symm ∘ e = id from e.symm_comp_self, submatrix_id_id] at h
    exact h
  apply Eventually.of_forall
  intro k P R hp
  obtain ⟨L,v,hv,he⟩ := (show A.Good (c k) from hc k) _ _ hp
  refine ⟨L,v ∘ e,?_,fun j hj => ?_⟩
  · intro hz
    apply hv
    funext j
    obtain ⟨r,rfl⟩ := e.surjective j
    exact congrFun hz r
  obtain ⟨hL,hz,hb⟩ := he j hj
  have hD : nodal (F.singleSet i) (y k) = F.singlePoly i := M.fixed_nodal _
  rw [hD]
  refine ⟨?_,hz,hb⟩
  rw [submatrix_mulVec_equiv,Function.comp_assoc,e.self_comp_symm,Function.comp_id,hL]
  rfl

end Arc.Frame

def Framed (M : F.Motion i q) (hn : 0<n) : Prop := ∀ (a : F.Params i), Arc.OnCurve F i q a →
  ∃ (ζ : ℂ) (_ : IsPrimitiveRoot ζ (2*(2*n))) (H : M.Arc a hn ζ), Nonempty H.Frame

theorem Framed.sites (h : M.Framed hn) : Nonempty (F.GeneralSites i) := by
  obtain ⟨P,hP,hg⟩ := Arc.generic F i q
  obtain ⟨a,ha⟩ := (line_avoid (F.base i) (2*(2*n)) hP).nonempty
  have he : Arc.OnCurve F i q a := Eventually.mono ha (fun _ ht => hg _ ht)
  obtain ⟨ζ,_,H,⟨A⟩⟩ := h a he
  exact A.generalSites he

theorem Framed.matrices (h : M.Framed hn) : ODE.MatrixFamily (F.doublesCount i) (F.nodePoly i) := by
  obtain ⟨P,hP,hg⟩ := Arc.generic F i q
  apply realize_arcs (card_freePairs p (F.σ i)) (squared p) (Arc.initial F i)
    (F.base i) (2*(2*n)) (fun j _ => Arc.diagonal j) hP
  intro a ha
  have he : Arc.OnCurve F i q a := ha.mono (fun _ ht => hg _ ht)
  obtain ⟨ζ,hζ,H,⟨A⟩⟩ := h a he
  exact ⟨A.slopes hζ he,rfl⟩

theorem framed_of_empty (M : F.Motion i q) (hn : 0<n) (hz : F.doublesCount i = 0) :
    M.Framed hn := by
  have he : F.freeSet i = ∅ := by
    rw [← Finset.card_eq_zero,FreeFrame.freeSet,card_freePairs]
    change 2 * F.doublesCount i = 0
    rw [hz,mul_zero]
  intro a _
  have hζ := Complex.isPrimitiveRoot_exp (2*(2*n)) (by omega)
  obtain ⟨H⟩ := M.arc_exists a hn hζ
  refine ⟨_,hζ,H,⟨⟨fun _ => F.leftFrame i,fun _ => 1,rfl,continuousAt_const,
    rfl,analyticAt_const,?_,?_,?_⟩⟩⟩ <;> simp [he]

end XXZ.Step60.Free.FreeFrame.Motion
end
end
section
-- PhaseThreeFreeArcFinal

/-! Reduction along signed cyclic perturbations in §4.
The input is confined to groups containing a doubly occupied pair. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free
open Step33 Step34 Step37

def ArcsAt (n : ℕ) : Prop :=
  ∃ (Y : MovingFamily n) (hn : 0 < n), ∀ i, 0 < Y.F.doublesCount i → (Y.M i).Framed hn

theorem ArcsAt.groups {n : ℕ} (h : ArcsAt n) : GroupsAt n := by
  obtain ⟨Y,hn,h⟩ := h
  have he (i) : (Y.M i).Framed hn := (Nat.eq_zero_or_pos (Y.F.doublesCount i)).elim
    ((Y.M i).framed_of_empty hn) (h i)
  exact ⟨Y.p,Y.F,fun i => (he i).matrices,fun i => (he i).sites⟩

theorem arcs_testProducts (h : ∀ᶠ n in atTop, ArcsAt n) : TestProducts :=
  groups_testProducts (h.mono fun _ hn => hn.groups)

open Arithmetic Step22 in
theorem arcs_log (h : ∀ᶠ n in atTop, ArcsAt n) :
    ∀ᶠ n in atTop, 0 ≤ Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ∧
      Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ≤
        52 * dimR n * lengthR n * Real.log (2 * lengthR n) :=
  groups_log (h.mono fun _ hn => hn.groups)

open Arithmetic Step22 in
theorem arcs_limits (h : ∀ᶠ n in atTop, ArcsAt n) (hl : LeadingBound) :
    (∃ c : ℝ, ∀ᶠ n in atTop, |angleValue (xxzPoly n) 2| ≤
      c * (Real.log (2 * lengthR n) / lengthR n)) ∧
    Tendsto (fun n => angleValue (xxzPoly n) 2) atTop (𝓝 0) ∧
    Tendsto geometricMean atTop (𝓝 (1/2)) :=
  groups_limits (h.mono fun _ hn => hn.groups) hl

end XXZ.Step60.Free
end
end
