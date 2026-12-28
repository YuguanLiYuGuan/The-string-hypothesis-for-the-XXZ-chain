import XXZ.PhaseThreeFreeLinearSystem
section
-- PhaseThreeFreeCommonTotal

/-! Step 60, free point §3. The zero of H in (4) is equivalent
to cancellation of the two actual scalar numerators in the
Baxter identity. The factor used by A(p,X) need only be
nonzero here. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step60.Free.Physical.Path
open Step37 Step37.FcWronskian Fusion Lifting
variable {n : ℕ} (p : Path)

theorem cosh_zero_coord : cosh (p.η 0) = 0 :=
  (mul_eq_zero.mp p.coord.self_of_nhds).resolve_left two_ne_zero

theorem sinh_sq_coord : sinh (p.η 0)^2 = -1 := by
  have h := cosh_sq_sub_sinh_sq (p.η 0)
  rw [p.cosh_zero_coord] at h
  linear_combination -h

theorem rel : p.V 0 ^ 2 = 1 - p.T 0 ^ 2 := by
  rw [V,T,cosh_add,p.cosh_zero_coord,mul_zero,zero_add,mul_pow,p.sinh_sq_coord]
  linear_combination cosh_sq_sub_sinh_sq (2*p.u 0)

theorem nonzero_T : p.T 0 ≠ 0 := by
  intro h
  apply p.nd
  rw [sinh_add,p.cosh_zero_coord,← T,h]
  ring

theorem shifted_T : cosh (2*(p.u 0+p.η 0)) = -p.T 0 := by
  rw [T, mul_add,cosh_add,cosh_two_mul (p.η 0),sinh_two_mul (p.η 0),p.cosh_zero_coord,p.sinh_sq_coord]
  ring

theorem point_value (θ : FcSite n) (u : ℂ) :
    prescribed θ (cosh (2*u)) = 2^(2*n) * sitePower θ u := by
  have h : (cosh (2*u)-1)/2 = s u := by
    rw [cosh_two_mul,s]
    linear_combination cosh_sq_sub_sinh_sq u / 2
  simp only [prescribed,sitePower,eval_prod,eval_sub,eval_X,eval_C,h]

theorem zero_total (θ : FcSite n) :
    hpart (p.T 0) (prescribed θ (p.T 0)) (prescribed θ (-p.T 0)) = 0 ↔
      p.total θ 0 = 0 := by
  have hh : p.total θ 0 = (p.factor n 0 * sinh (p.η 0)) *
      ((1+p.T 0)*sitePower θ (p.u 0+p.η 0) - (1-p.T 0)*sitePower θ (p.u 0)) := by
    rw [total,A,D,numeratorA,numeratorD,sinh_add,cosh_add,p.cosh_zero_coord,T,cosh_two_mul]
    linear_combination (p.factor n 0 * sinh (p.η 0) *
      (sitePower θ (p.u 0+p.η 0)-sitePower θ (p.u 0))) * cosh_sq_sub_sinh_sq (p.u 0)
  have hf : p.factor n 0 ≠ 0 := div_ne_zero (pow_ne_zero _ (div_ne_zero p.nz p.nu)) (p.den_ne _)
  have ht : prescribed θ (p.T 0) = 2^(2*n) * sitePower θ (p.u 0) := point_value _ _
  have hs : prescribed θ (-p.T 0) = 2^(2*n) * sitePower θ (p.u 0+p.η 0) := by
    rw [←p.shifted_T,point_value]
  rw [hh,hpart,ht,hs,div_eq_zero_iff,or_iff_left (mul_ne_zero two_ne_zero p.nonzero_T),
    mul_eq_zero,or_iff_right (mul_ne_zero hf p.nz)]
  rw [show (1+p.T 0)*(2^(2*n)*sitePower θ (p.u 0+p.η 0)) -
      (1-p.T 0)*(2^(2*n)*sitePower θ (p.u 0)) =
      2^(2*n)*((1+p.T 0)*sitePower θ (p.u 0+p.η 0) -
        (1-p.T 0)*sitePower θ (p.u 0)) by ring]
  exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ two_ne_zero))

end XXZ.Step60.Free.Physical.Path
end
end
section
-- PhaseThreeFreeCommonSingles

/-! Step 60, free point §§2–3. On every pair outside the free
set choose the sign of the actually occupied single mode. This
makes D(w)=0 and D(−w) nonzero. -/
noncomputable section
open Polynomial Lagrange Finset
namespace XXZ.Step60.Free
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n}

private theorem signed_inj (p : Pairing n) : Function.Injective (signedNode p) := by
  intro a b he
  unfold signedNode at he
  rw [div_eq_mul_inv,div_eq_mul_inv] at he
  exact node_injective p (Complex.ofReal_injective (inv_injective
    (mul_left_cancel₀ (by norm_num : (-2:ℂ) ≠ 0) he)))

private theorem signed_opp (p : Pairing n) (a : Fin (2*n)) :
    signedNode p (partner p a) = -signedNode p a := by
  rw [signedNode,signedNode,node_partner,Complex.ofReal_neg,div_neg_eq_neg_div]

namespace FreeFrame
variable (F : FreeFrame p)

theorem sign_exists (i : Word n) (j : Fin n) (hj : j ∉ F.freeSet i) :
    ∃ w : ℂ, w^2 = squared p j ∧ (F.singlePoly i).eval w = 0 ∧
      (F.singlePoly i).eval (-w) ≠ 0 := by
  have h : ∃ a ∈ F.singleSet i, signedNode p a ^ 2 = squared p j := by
    rw [freeSet,pair_mem_freePairs_iff] at hj
    by_cases he : p (j,true) ∈ F.singleSet i
    · exact ⟨_,he,rfl⟩
    refine ⟨p (j,false),by_contra fun hn => hj ⟨he,hn⟩,?_⟩
    rw [←partner_true,signed_opp,neg_sq]
    rfl
  obtain ⟨a,ha,ht⟩ := h
  refine ⟨_,ht,eval_nodal_at_node ha,eval_nodal_not_at_node ?_⟩
  intro k hk he
  rw [←signed_opp] at he
  have h' := signed_inj p he
  exact ((mem_singles p (F.σ i) a).mp ha).2
    (h' ▸ ((mem_singles p (F.σ i) k).mp hk).1)

namespace PhysicalSites
variable {F} {i : Word n} (S : F.PhysicalSites i)

theorem compatible {u : F.Params i} (h : S.variation.Regular u)
    (hd : S.D u = F.singlePoly i)
    (hs : ∀ j ∉ F.freeSet i, S.x u j = squared p j)
    (he : ∀ j, (S.path u j).total (S.θ u) 0 = 0)
    (hc : ODE.low (F.doublesCount i) (S.f u) = u) :
    ∃ g : Lifting.Nodes n, Lifting.Conditions g (F.freeSet i) (S.θ u)
      (F.doublesCount i) u (squared p) (S.D u) (S.f u) := by
  have aux (j : Fin n) : ∃ w : ℂ, w^2 = S.x u j ∧
      (j ∉ F.freeSet i → (S.D u).eval w = 0 ∧ (S.D u).eval (-w) ≠ 0) ∧
      (j ∈ F.freeSet i → (S.D u).eval w ≠ 0 ∧ (S.D u).eval (-w) ≠ 0) := by
    by_cases hj : j ∈ F.freeSet i
    · exact ⟨(S.path u j).V 0,rfl,fun hn => (hn hj).elim,fun _ => (h.units j hj).2.2⟩
    rw [hd,hs j hj]
    obtain ⟨w,hw,hz⟩ := F.sign_exists i j hj
    exact ⟨w,hw,fun _ => hz,fun hn => (hj hn).elim⟩
  choose w hw hz hn using aux
  have hx : (fun j => w j ^ 2) = S.x u := funext hw
  let g : Lifting.Nodes n := ⟨w,fun j => (S.path u j).T 0,
    fun j h' => h.nonzero j ((hw j).symm.trans (by rw [h'];norm_num)),
    fun j => (S.path u j).nonzero_T,fun j => (hw j).trans (S.path u j).rel,
    by rw [hx];exact h.distinct⟩
  have hg : g.x = S.x u := hx
  refine ⟨g,?_,card_freePairs p (F.σ i),nodal_monic,?_,hc,?_,hn,?_⟩
  · rw [D,natDegree_nodal]
    exact card_decomp p (F.σ i)
  · rw [hg];rfl
  · intro j hj
    exact ⟨(hz j hj).1,(hz j hj).2,(hw j).trans (hs j hj)⟩
  exact funext fun j => ((S.path u j).zero_total (S.θ u)).mpr (he j)

end PhysicalSites
end FreeFrame
end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreeCommonLink

/-! Step 60, free point §§2–4. It is sufficient to vary the
2b low coefficients with the single sites held fixed, and to
verify identities on the unperturbed X=0 transfer at these sites.
No polynomial solution or derivative in X is required as spectral
input. -/
noncomputable section
open Polynomial Matrix Filter Lagrange
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free
open XXZ.Step60.Free.ODE Recovery
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n}

namespace FreeFrame.PhysicalSites
variable {F : FreeFrame p} {i : Word n} (S : F.PhysicalSites i)

structure Common (c : ℂ) (u : F.Params i) : Prop where
  coordinates : low (F.doublesCount i) (S.f u) = u
  fixedD : S.D u = F.singlePoly i
  fixedX : ∀ j ∉ F.freeSet i, S.x u j = squared p j
  zero : ∀ j, (S.path u j).total (S.θ u) 0 = 0
  auxiliary : (S.probe u).V 0 = c
  anisotropy : (S.probe u).η 0 = (S.probe (F.base i)).η 0
  common : ∀ j ∈ F.freeSet i, (S.path u j).η = (S.probe u).η
  kernel : ∀ v, (S.probe u).defect (S.θ u) (S.D u) *ᵥ v = 0 → S.R u *ᵥ (S.L u *ᵥ v) = v
  scalar : ∀ j ∈ F.freeSet i, S.L u * (S.path u j).transfer (S.θ u) 0 = 0

theorem deforms {c : ℂ} (hd : closure {u | S.Common c u} ∈ 𝓝 (F.base i)) :
    closure {u | S.Deformation c u} ∈ 𝓝 (F.base i) := by
  obtain ⟨q,hq,hg⟩ := Lifting.generic_lift (F.doublesCount i) (squared p)
  filter_upwards [Recovery.closure_inter hd hq,S.variation.regular_near.eventually_nhds]
    with u hu hs
  apply mem_closure_iff_frequently.mpr
  intro hn
  apply mem_closure_iff_frequently.mp hu
  refine (hn.and hs).mono ?_
  rintro v ⟨hn',hr⟩ ⟨hv,hv'⟩
  have h : S.Common c v := hv
  obtain ⟨g,hg'⟩ := S.compatible hr h.fixedD h.fixedX h.zero h.coordinates
  exact hn' ⟨h.coordinates,h.auxiliary,h.anisotropy,h.common,h.kernel,h.scalar,
    hg v hv' g _ _ _ _ hg'⟩

end FreeFrame.PhysicalSites

def CommonAt (n : ℕ) : Prop :=
  ∃ (p : Pairing n) (F : FreeFrame p), ∀ i, ∃ (S : F.PhysicalSites i) (c : ℂ),
    S.Centre c ∧ closure {u | S.Common c u} ∈ 𝓝 (F.base i)

theorem CommonAt.deformed (h : CommonAt n) : DeformedAt n := by
  obtain ⟨p,F,h⟩ := h
  refine ⟨p,F,fun i => ?_⟩
  obtain ⟨S,c,hc,hS⟩ := h i
  exact ⟨S,c,hc,S.deforms hS⟩

theorem common_testProducts (h : ∀ᶠ n in atTop, CommonAt n) : TestProducts :=
  deformed_testProducts (h.mono fun _ hn => hn.deformed)

open Arithmetic Step22 in
theorem common_log (h : ∀ᶠ n in atTop, CommonAt n) :
    ∀ᶠ n in atTop, 0 ≤ Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ∧
      Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ≤
        52 * dimR n * lengthR n * Real.log (2 * lengthR n) :=
  deformed_log (h.mono fun _ hn => hn.deformed)

open Arithmetic Step22 in
theorem common_limits (h : ∀ᶠ n in atTop, CommonAt n) (hl : LeadingBound) :
    (∃ c : ℝ, ∀ᶠ n in atTop, |angleValue (xxzPoly n) 2| ≤
      c * (Real.log (2 * lengthR n) / lengthR n)) ∧
    Tendsto (fun n => angleValue (xxzPoly n) 2) atTop (𝓝 0) ∧
    Tendsto geometricMean atTop (𝓝 (1/2)) :=
  deformed_limits (h.mono fun _ hn => hn.deformed) hl

end XXZ.Step60.Free
end
end
