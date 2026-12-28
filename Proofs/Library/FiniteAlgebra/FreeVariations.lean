import XXZ.PhaseThreeFreeRecoverMatrices
section
-- PhaseThreeFreeVariation

/-! Step 60, free point §§3–4. The data consist of differentiable
compressed derivatives as functions of the independent low
coefficients of f and a generic scalar Baxter realization. No
operator realization for P,R is part of these data. The regular
denominators are verified at the homogeneous point and persist on a
neighbourhood. -/
noncomputable section
open Polynomial Matrix Filter Lagrange
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.FreeFrame
open XXZ.Step60.Free.ODE Recovery
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n} (F : FreeFrame p)

def doublesCount (i : Word n) := (doubles p (F.σ i)).card
abbrev Params (i : Word n) := Domain (F.doublesCount i)
abbrev Row (i : Word n) := Size (F.doublesCount i)
abbrev Ops (i : Word n) := Matrices (F.doublesCount i)
def base (i : Word n) : F.Params i := low (F.doublesCount i) (F.nodePoly i)

def numberColumn (i : Word n) : ↥(F.columns i) ≃ F.Row i :=
  Fintype.equivFinOfCardEq (F.columns_card i)

def orderedCompression (i : Word n) (j : Fin n) : F.Ops i :=
  (F.compression i (sample p j)).submatrix (F.numberColumn i).symm (F.numberColumn i).symm

structure Variation (i : Word n) where
  y : F.Params i → Fin (2*n) → ℂ
  t : F.Params i → Fin n → ℂ
  a : F.Params i → Fin n → ℂ
  s : F.Params i → Fin n → ℂ
  A : F.Params i → Fin n → F.Ops i
  y₀ : y (F.base i) = signedNode p
  t₀ : ∀ j ∈ F.freeSet i, t (F.base i) j = fixedT (sample p j)
  a₀ : ∀ j ∈ F.freeSet i, a (F.base i) j = fixedA (sample p j)
  s₀ : ∀ j ∈ F.freeSet i, s (F.base i) j = fixedVac n (sample p j)
  A₀ : ∀ j ∈ F.freeSet i, A (F.base i) j = F.orderedCompression i j
  smooth : ∀ᶠ u in 𝓝 (F.base i), (∀ k, DifferentiableAt ℂ (fun c => y c k) u) ∧
    ∀ j ∈ F.freeSet i,
      DifferentiableAt ℂ (fun c => t c j) u ∧ DifferentiableAt ℂ (fun c => a c j) u ∧
      DifferentiableAt ℂ (fun c => s c j) u ∧ DifferentiableAt ℂ (fun c => A c j) u

namespace Variation
variable {F} {i : Word n} (V : F.Variation i)

def w (u : F.Params i) (j : Fin n) := V.y u (mode p j)
def x (u : F.Params i) (j : Fin n) := V.w u j ^ 2
def D (u : F.Params i) := nodal (F.singleSet i) (V.y u)

def plus (u : F.Params i) (j : Fin n) := (V.D u).eval (V.w u j)
def minus (u : F.Params i) (j : Fin n) := (V.D u).eval (-V.w u j)
def dminus (u : F.Params i) (j : Fin n) := (derivative (V.D u)).eval (-V.w u j)
def ell (u : F.Params i) (j : Fin n) : F.Ops i :=
  normalSlope (V.w u j) (V.t u j) (V.a u j) (V.s u j)
    (V.plus u j) (V.minus u j) (V.dminus u j) (V.A u j)

/-- Equation (4) and the generic-site transfer input, including
the common eigenvector for the compressed derivative matrices. -/
def Good (u : F.Params i) : Prop :=
  low (F.doublesCount i) (nodal (F.freeSet i) (V.x u)) = u ∧
    ∀ P R, ODE.Pair (nodal (F.freeSet i) (V.x u)) P R →
      ∃ (L : Fin n → ℂ) (v : F.Row i → ℂ), v ≠ 0 ∧
        ∀ j ∈ F.freeSet i, V.A u j *ᵥ v = L j • v ∧ P.eval (V.x u j) ≠ 0 ∧
          Nonempty (Baxter.Branch (V.D u) P
            (V.w u j) (V.t u j) (V.a u j) (V.s u j) (L j))

structure Regular (u : F.Params i) : Prop where
  distinct : Function.Injective (V.x u)
  nonzero : ∀ j, V.x u j ≠ 0
  units : ∀ j ∈ F.freeSet i,
    V.t u j ≠ 0 ∧ V.a u j ≠ 0 ∧ V.plus u j ≠ 0 ∧ V.minus u j ≠ 0

theorem at_base : V.x (F.base i) = squared p := by
  funext j
  rw [x,w,V.y₀]
  rfl

theorem regular_base : V.Regular (F.base i) := by
  refine ⟨by rw [V.at_base];exact squared_injective p,by rw [V.at_base];exact squared_ne p,?_⟩
  intro j hj
  have hz : SpectralPoint p (mode p j) (sample p j) := point_spec _ _
  have hd : 1-(sample p j)^2 ≠ 0 := sub_ne_zero.mpr hz.sq_ne.symm
  rw [V.t₀ j hj,V.a₀ j hj,fixedT,fixedA,plus,minus,D,w,V.y₀]
  exact ⟨div_ne_zero hd hz.numerator_ne,div_ne_zero (by norm_num) hd,F.single_ne i j hj⟩

theorem regular_near : ∀ᶠ u in 𝓝 (F.base i), V.Regular u := by
  have h := V.smooth.self_of_nhds
  have hx (j) : ContinuousAt (fun u => V.x u j) (F.base i) :=
    ((h.1 (mode p j)).pow 2).continuousAt
  have hs := V.regular_base
  have hi : ∀ᶠ u in 𝓝 (F.base i), Function.Injective (V.x u) := by
    have ht (j k) : ∀ᶠ u in 𝓝 (F.base i), V.x u j = V.x u k → j = k := by
      by_cases he : j = k
      · exact Eventually.of_forall fun _ _ => he
      have hn := (hx j).sub (hx k)
      filter_upwards [hn.tendsto.eventually_ne (sub_ne_zero.mpr (hs.distinct.ne he))]
        with u hu
      exact fun h' => (hu (sub_eq_zero.mpr h')).elim
    filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (ht j))] with u hu
    exact fun _ _ => hu _ _
  have hu (j) (hj : j ∈ F.freeSet i) :
      ∀ᶠ u in 𝓝 (F.base i), V.t u j ≠ 0 ∧ V.a u j ≠ 0 ∧ V.plus u j ≠ 0 ∧ V.minus u j ≠ 0 := by
    obtain ⟨nt,na,np,nm⟩ := hs.units j hj
    have dw := h.1 (mode p j)
    exact ((h.2 j hj).1.continuousAt.tendsto.eventually_ne nt).and
      (((h.2 j hj).2.1.continuousAt.tendsto.eventually_ne na).and
        (((eval_diff (F.singleSet i) h.1 dw).continuousAt.tendsto.eventually_ne np).and
          ((eval_diff (F.singleSet i) h.1 dw.neg).continuousAt.tendsto.eventually_ne nm)))
  filter_upwards [hi, eventually_all.mpr (fun j => (hx j).tendsto.eventually_ne (hs.nonzero j)),
    (F.freeSet i).eventually_all.mpr hu] with u hi' hn hu'
  exact ⟨hi',hn,hu'⟩

end Variation
end XXZ.Step60.Free.FreeFrame
end
end
section
-- PhaseThreeFreeVariationCalc

/-! Step 60, free point §4. Recover the matrix identities near the
centre by continuity from the same dense set on which (5) was
obtained. Differentiability and normality at the centre needed for
the local inverse theorem are consequences of the compression data. -/
noncomputable section
open Polynomial Matrix Filter Lagrange
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.FreeFrame.Variation
open XXZ.Step60.Free.ODE Recovery
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} (V : F.Variation i)

theorem differential : ∀ᶠ u in 𝓝 (F.base i),
    (∀ j, DifferentiableAt ℂ (fun c => V.x c j) u) ∧
    ∀ j ∈ F.freeSet i, DifferentiableAt ℂ (fun c => V.ell c j) u := by
  filter_upwards [V.regular_near,V.smooth] with u hu hd
  refine ⟨fun j => (hd.1 (mode p j)).pow 2,fun j hj => ?_⟩
  obtain ⟨ht,ha,hs,hA⟩ := hd.2 j hj
  obtain ⟨nt,na,_,nm⟩ := hu.units j hj
  have dw := hd.1 (mode p j)
  have nw : V.w u j ≠ 0 := fun he => hu.nonzero j (by rw [x,he];norm_num)
  exact normalSlope_diff dw ht ha hs (eval_diff (F.singleSet i) hd.1 dw)
    (eval_diff (F.singleSet i) hd.1 dw.neg) (der_eval_diff (F.singleSet i) hd.1 dw.neg)
    hA nw nt na nm

theorem diagonal_base (j : Fin n) (hj : j ∈ F.freeSet i) (r s : F.Row i) (hrs : r ≠ s) :
    V.ell (F.base i) j r s = 0 := by
  apply normalSlope_diagonal hrs
  rw [V.A₀ j hj,orderedCompression,F.compression_diagonal,submatrix_apply,
    diagonal_apply_ne _ ((F.numberColumn i).symm.injective.ne hrs)]

theorem acts {u : F.Params i} (hu : V.Regular u) (hg : V.Good u) :
    Acts (F.freeSet i) (V.x u) (V.ell u) := by
  refine ⟨hu.distinct,hu.nonzero,?_⟩
  intro P R h
  obtain ⟨L,v,hv,he⟩ := hg.2 P R h
  refine ⟨v,hv,fun j hj => ?_⟩
  obtain ⟨hL,hz,⟨hb⟩⟩ := he j hj
  obtain ⟨nt,na,np,nm⟩ := hu.units j hj
  have nw : V.w u j ≠ 0 := fun he => hu.nonzero j (by rw [x,he];norm_num)
  have hr := regular_formula hb h (hu.nonzero j) (eval_nodal_at_node hj)
    (ODE.simple hu.distinct hj) hz np nm
  exact normalSlope_value nw nt na np nm hr hL

theorem matrixFamily (hd : closure {u | V.Good u} ∈ 𝓝 (F.base i)) :
    ODE.MatrixFamily (F.doublesCount i) (F.nodePoly i) := by
  refine realization (card_freePairs p (F.σ i)) (F.base i) V.x V.ell V.differential
    V.diagonal_base ?_
  filter_upwards [hd,V.regular_near.eventually_nhds] with u hu hr
  apply mem_closure_iff_frequently.mpr
  intro h
  exact mem_closure_iff_frequently.mp hu
    ((h.and hr).mono fun c hc hg => hc.1 ⟨hg.1,V.acts hc.2 hg⟩)

end XXZ.Step60.Free.FreeFrame.Variation
end
end
section
-- PhaseThreeFreeVariations

/-! Step 60, free point §§3–4. Use one and the same family of
compressed derivatives to obtain the inverse branches of (4)
and to identify the limiting joint spectra on the actual columns. -/
noncomputable section
open Polynomial Matrix Filter Lagrange
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free
open XXZ.Step60.Free.ODE Recovery
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n}

namespace FreeFrame.Variation

theorem generalSites (V : F.Variation i) (hd : closure {u | V.Good u} ∈ 𝓝 (F.base i)) :
    Nonempty (F.GeneralSites i) := by
  obtain ⟨c,hc,ht⟩ := mem_closure_iff_seq_limit.mp (mem_of_mem_nhds hd)
  let e := F.numberColumn i
  have hs := V.smooth.self_of_nhds
  refine ⟨⟨V.y ∘ c,V.t ∘ c,V.a ∘ c,V.s ∘ c,
    fun k j => (V.A (c k) j).submatrix e e,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j
    have h := (hs.1 j).continuousAt.tendsto.comp ht
    rw [V.y₀] at h
    exact h
  · intro j hj
    have h := (hs.2 j hj).1.continuousAt.tendsto.comp ht
    rw [V.t₀ j hj] at h
    exact h
  · intro j hj
    have h := (hs.2 j hj).2.1.continuousAt.tendsto.comp ht
    rw [V.a₀ j hj] at h
    exact h
  · intro j hj
    have h := (hs.2 j hj).2.2.1.continuousAt.tendsto.comp ht
    rw [V.s₀ j hj] at h
    exact h
  · intro j hj
    have ha := (hs.2 j hj).2.2.2.continuousAt.tendsto.comp ht
    have hm : Continuous (fun A : F.Ops i => A.submatrix e e) :=
      continuous_matrix fun k l => continuous_id.matrix_elem (e k) (e l)
    have h := (hm.tendsto _).comp ha
    change Tendsto _ _ (𝓝 ((V.A (F.base i) j).submatrix e e)) at h
    rw [V.A₀ j hj,orderedCompression,submatrix_submatrix,
      show (F.numberColumn i).symm ∘ e = id from e.symm_comp_self, submatrix_id_id] at h
    exact h
  apply Eventually.of_forall
  intro k P R hp
  obtain ⟨L,v,hv,he⟩ := (show V.Good (c k) from hc k).2 _ _ hp
  refine ⟨L,v ∘ e,?_,fun j hj => ?_⟩
  · intro hz
    apply hv
    funext j
    obtain ⟨r,rfl⟩ := e.surjective j
    exact congrFun hz r
  obtain ⟨hL,hz,hb⟩ := he j hj
  refine ⟨?_,hz,hb⟩
  rw [submatrix_mulVec_equiv,Function.comp_assoc,e.self_comp_symm,Function.comp_id,hL]
  rfl

end FreeFrame.Variation

def VariationsAt (n : ℕ) : Prop :=
  ∃ (p : Pairing n) (F : FreeFrame p), ∀ i, ∃ V : F.Variation i,
    closure {u | V.Good u} ∈ 𝓝 (F.base i)

theorem VariationsAt.groups (h : VariationsAt n) : GroupsAt n := by
  obtain ⟨p,F,h⟩ := h
  choose V hv using h
  exact ⟨p,F,fun i => (V i).matrixFamily (hv i),fun i => (V i).generalSites (hv i)⟩

theorem variations_testProducts (h : ∀ᶠ n in atTop, VariationsAt n) : TestProducts :=
  groups_testProducts (h.mono fun _ hn => hn.groups)

open Arithmetic Step22 in
theorem variations_log (h : ∀ᶠ n in atTop, VariationsAt n) :
    ∀ᶠ n in atTop, 0 ≤ Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ∧
      Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ≤
        52 * dimR n * lengthR n * Real.log (2 * lengthR n) :=
  groups_log (h.mono fun _ hn => hn.groups)

open Arithmetic Step22 in
theorem variations_limits (h : ∀ᶠ n in atTop, VariationsAt n) (hl : LeadingBound) :
    (∃ c : ℝ, ∀ᶠ n in atTop, |angleValue (xxzPoly n) 2| ≤
      c * (Real.log (2 * lengthR n) / lengthR n)) ∧
    Tendsto (fun n => angleValue (xxzPoly n) 2) atTop (𝓝 0) ∧
    Tendsto geometricMean atTop (𝓝 (1/2)) :=
  groups_limits (h.mono fun _ hn => hn.groups) hl

end XXZ.Step60.Free
end
end
