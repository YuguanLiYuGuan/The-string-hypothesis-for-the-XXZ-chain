import XXZ.PhaseThreePrimitiveLines
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-! Step 61 resolve §4. Continue identities of the actual homogeneous
matrices from the positive real ray. All equalities after continuation
hold on a punctured neighbourhood, with no convention at a pole. -/
noncomputable section
open Polynomial Matrix Complex Filter Finset
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step37 FcWronskian Fixed.Comparison

variable {n : ℕ} {α : ℂ} {v : ℂ → Word n → ℂ}
  {f g : Line n → ℂ} {a b : ℂ → ℂ}

def Entries (M : ℂ → Sq n ℂ) : Prop :=
  ∀ i j, Meromorphic (fun z => M z i j)

theorem ray {F : ℂ → ℂ} (h : Meromorphic F)
    (he : ∀ x : ℝ, 0 < x → F x = 0) (α : ℂ) : F =ᶠ[𝓝[≠] α] 0 := by
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := ({1} : Set ℝ)ᶜ))
    exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx =>
      fun e => hx (ofReal_eq_one.mp e))
  have hz : F =ᶠ[𝓝[≠] 1] 0 := by
    apply (h 1).frequently_zero_iff_eventuallyEq_zero.mp
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))]
      with x hx using he x hx
  exact meromorphicOrderAt_eq_top_iff.mp
    (h.meromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ 1) (Set.mem_univ α) (meromorphicOrderAt_eq_top_iff.mpr hz))

theorem matrix_zero {M : ℂ → Sq n ℂ} (hm : Entries M)
    (he : ∀ p : Line n, M p.η *ᵥ p.v = 0) (α : ℂ) :
    ∀ᶠ z in 𝓝[≠] α, M z = 0 := by
  have hr (x : ℝ) (hx : 0 < x) : M x = 0 := by
    obtain ⟨p,hp,w,hw⟩ := lines_exist n hx
    apply Step60.Fusion.zero_of_span _ w w.span_eq
    intro i
    simpa only [hp,hw] using he (p i)
  have h (i j : Word n) : ∀ᶠ z in 𝓝[≠] α, M z i j = 0 :=
    ray (hm i j) (fun x hx => by rw [hr x hx]; rfl) α
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with z hz
  exact Matrix.ext hz

/-- The same family acts by f on the real rays and by a on the
specified line near α. No continuity of the chosen real bases is used. -/
def Related (α : ℂ) (v : ℂ → Word n → ℂ) (f : Line n → ℂ) (a : ℂ → ℂ) : Prop :=
  MeromorphicAt a α ∧ ∃ M : ℂ → Sq n ℂ, Entries M ∧
    (∀ p, M p.η *ᵥ p.v = f p • p.v) ∧
    ∀ᶠ z in 𝓝[≠] α, M z *ᵥ v z = a z • v z

namespace Related

theorem scalar (v : ℂ → Word n → ℂ) (α : ℂ) (ha : Meromorphic a) :
    Related α v (fun p => a p.η) a := by
  refine ⟨ha α,fun z => a z • 1,?_,fun p => ?_,.of_forall fun z => ?_⟩
  · intro i j
    exact ha.mul (Meromorphic.const _)
  · rw [smul_mulVec,one_mulVec]
  · rw [smul_mulVec,one_mulVec]

theorem const (c : ℂ) : Related α v (fun _ => c) (fun _ => c) :=
  scalar _ _ (Meromorphic.const c)

theorem add (ha : Related α v f a) (hb : Related α v g b) :
    Related α v (fun p => f p + g p) (fun z => a z + b z) := by
  obtain ⟨h,M,hm,he,he'⟩ := ha
  obtain ⟨k,N,hn,hg,hg'⟩ := hb
  refine ⟨h.add k,fun z => M z+N z,fun i j => (hm i j).add (hn i j),?_,?_⟩
  · intro p; rw [add_mulVec,he,hg,add_smul]
  filter_upwards [he',hg'] with z h1 h2
  rw [add_mulVec,h1,h2,add_smul]

theorem sub (ha : Related α v f a) (hb : Related α v g b) :
    Related α v (fun p => f p - g p) (fun z => a z - b z) := by
  obtain ⟨h,M,hm,he,he'⟩ := ha
  obtain ⟨k,N,hn,hg,hg'⟩ := hb
  refine ⟨h.sub k,fun z => M z-N z,fun i j => (hm i j).sub (hn i j),?_,?_⟩
  · intro p; rw [sub_mulVec,he,hg,sub_smul]
  filter_upwards [he',hg'] with z h1 h2
  rw [sub_mulVec,h1,h2,sub_smul]

theorem mul (ha : Related α v f a) (hb : Related α v g b) :
    Related α v (fun p => f p * g p) (fun z => a z * b z) := by
  obtain ⟨h,M,hm,he,he'⟩ := ha
  obtain ⟨k,N,hn,hg,hg'⟩ := hb
  refine ⟨h.mul k,fun z => M z*N z,?_,?_,?_⟩
  · intro i j x
    simp only [Matrix.mul_apply]
    exact MeromorphicAt.fun_sum (fun k _ => ((hm i k).mul (hn k j)) x)
  · intro p; rw [←mulVec_mulVec,hg,mulVec_smul,he,smul_smul,mul_comm]
  filter_upwards [he',hg'] with z h1 h2
  rw [←mulVec_mulVec,h2,mulVec_smul,h1,smul_smul,mul_comm]

theorem sum {ι : Type} (s : Finset ι) {F : ι → Line n → ℂ} {A : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, Related α v (F i) (A i)) :
    Related α v (fun p => ∑ i ∈ s, F i p) (fun z => ∑ i ∈ s, A i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (v:=v) (α:=α) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem eq (ha : Related α v f a) (hb : Related α v g b)
    (hv : ∀ᶠ z in 𝓝 α, v z ≠ 0) (he : ∀ p, f p = g p) :
    a =ᶠ[𝓝[≠] α] b := by
  obtain ⟨_,M,hm,h,h'⟩ := ha.sub hb
  have hz := matrix_zero hm (fun p => by simp only [h,he,sub_self,zero_smul]) α
  filter_upwards [hz,h',hv.filter_mono nhdsWithin_le_nhds] with z he' hl hn
  rw [he',zero_mulVec] at hl
  exact sub_eq_zero.mp ((smul_eq_zero.mp hl.symm).resolve_right hn)

end Related
end XXZ.Step61.Site

