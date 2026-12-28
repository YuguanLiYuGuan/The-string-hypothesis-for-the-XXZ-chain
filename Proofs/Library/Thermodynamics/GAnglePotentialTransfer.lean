import XXZ.PhaseFourGAnglePotentialData
import XXZ.PhaseFourSiteStripPeriod
import XXZ.PhaseFourLineFormula

/-! Step 70, step70_assignment.md (3).
Reflection reverses a segment of the transfer sum. In particular,
the two outer factors in the quotient are conjugate on the real
axis. This comparison does not require a denominator in Q. -/
noncomputable section
open Set Real Polynomial Filter
open scoped Topology ComplexConjugate
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Step65.Ray
open Harmonic Fusion Contour Phase
attribute [local instance] XXZ.Step70.Harmonic.period

variable {a α : ℝ} {n b e : ℕ} {z : ℂ}
  {t : Contour.Extension α} {K : Set ℂ}

theorem edgeArg_reflection (a : ℝ) (z : ℂ)
    (hb : b < e) (he : e ≤ t.u+2*t.v+1) :
    conj (edgeArg t a b (conj z))-((e-b-1:ℕ):ℂ)*atAngle a =
      edgeArg t a (t.u+2*t.v+1-e) z + (-t.m:ℤ)*(π*Complex.I) := by
  rw [edgeArg_eq,edgeArg_eq,map_div₀,map_add,map_mul,starRingEnd_self_apply,
    Complex.conj_ofReal,Complex.conj_I,map_ofNat]
  unfold evalAngle atAngle
  rw [Nat.cast_sub (show 1 ≤ e-b by omega),Nat.cast_sub hb.le]
  push_cast [Nat.cast_sub he]
  ring

/-- Reflect the interval [b,e) in the full interval [0,u+2v]. -/
theorem transferSum_reflection (d : Step65.Physical.Data n a) (ha : a ∈ Ioo (0:ℝ) 1)
    (hi : Irrational a) (r : Word n) (hb : b < e) (he : e ≤ t.u+2*t.v+1)
    (hz : z.re ≠ 0) :
    flip (transferSum t d r b e) z =
      transferSum t d r (t.u+2*t.v+1-e) (t.u+2*t.v+1-b) z := by
  have h0 : (conj z).re ≠ 0 := by simpa
  simp only [Phase.flip,Function.comp_apply,transferSum]
  rw [probe_conj d ha hi r _ (edgeArg_off h0 _ _ _),edgeArg_reflection a z hb he,
    probe_period d ha hi r _ (edgeArg_off hz _ _ _) (-t.m)]
  rw [show t.u+2*t.v+1-b-(t.u+2*t.v+1-e) = e-b by omega]

/-- The factors are evaluated on the actual eigenline. -/
def actualFactors (t : Contour.Extension α) (d : Step65.Physical.Data n a)
    (r : Word n) : Factors where
  U := transferSum t d r t.v (t.u+t.v)
  Z := transferSum t d r 0 (t.u+2*t.v)
  W := transferSum t d r (t.u+t.v+1) (t.u+2*t.v+1)
  T := sites t n (Q n (d.w r)) a (t.u+t.v)
  G := sites t n (Q n (d.w r)) a (t.u+2*t.v)

theorem actualFactors_flip_W (t : Contour.Extension α) (d : Step65.Physical.Data n a)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (r : Word n) (hz : z.re ≠ 0) :
    flip (actualFactors t d r).W z = transferSum t d r 0 t.v z := by
  have hv := t.hv
  have h := transferSum_reflection (t:=t) d ha hi r
    (show t.u+t.v+1 < t.u+2*t.v+1 by omega) le_rfl hz
  rwa [Nat.sub_self,show t.u+2*t.v+1-(t.u+t.v+1) = t.v by omega] at h

theorem actualFactors_flip_U (t : Contour.Extension α) (d : Step65.Physical.Data n a)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (r : Word n) (hz : z.re ≠ 0) :
    flip (actualFactors t d r).U z = transferSum t d r (t.v+1) (t.u+t.v+1) z := by
  have hu := t.hu
  have h := transferSum_reflection (t:=t) d ha hi r
    (show t.v < t.u+t.v by omega) (by omega) hz
  rwa [show t.u+2*t.v+1-(t.u+t.v) = t.v+1 by omega,
    show t.u+2*t.v+1-t.v = t.u+t.v+1 by omega] at h

theorem actualFactors_flip_Z (t : Contour.Extension α) (d : Step65.Physical.Data n a)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (r : Word n) (hz : z.re ≠ 0) :
    flip (actualFactors t d r).Z z = transferSum t d r 1 (t.u+2*t.v+1) z := by
  have hu := t.hu
  have h := transferSum_reflection (t:=t) d ha hi r
    (show 0 < t.u+2*t.v by omega) (by omega) hz
  rwa [show t.u+2*t.v+1-(t.u+2*t.v) = 1 by omega,Nat.sub_zero] at h

theorem physicalSegment_psi (t : Contour.Extension α) (d : Step65.Physical.Data n a)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (r : Word n)
    (hc : IsCompact K) (hx : ∀ z ∈ K, z.re ≠ 0)
    (hr : ∀ z ∈ frontier K, bandRegular t n (Q n (d.w r)) a z) (hz : z ∈ K) :
    (physicalSegment t d ha hi r hc hx hr).psi t.v (t.u+t.v) z =
      (actualFactors t d r).psi z := by
  simp only [Factors.psi,Pi.div_apply,Pi.mul_apply,actualFactors_flip_W t d ha hi r (hx z hz)]
  rfl

theorem actualFactors_T (t : Contour.Extension α) (d : Step65.Physical.Data n a) (r : Word n) :
    (actualFactors t d r).T = actualSite n (tAngle t a) :=
  funext (sites_eq t n (Q n (d.w r)) a (t.u+t.v))

theorem actualFactors_G (t : Contour.Extension α) (d : Step65.Physical.Data n a) (r : Word n) :
    (actualFactors t d r).G = actualSite n (gAngle t a) := by
  funext z
  change sites t n (Q n (d.w r)) a (t.u+2*t.v) z = _
  rw [sites_eq,←actualSite_period n (gAngle t a) (1-t.n)]
  congr 2
  unfold gAngle
  push_cast
  ring

theorem actualFactors_limits (t : Contour.Extension α) {β : ℕ → ℝ}
    (d : ∀ n, Step65.Physical.Data n (β n)) (r : ∀ n, Word n)
    {l M : ℝ} (hl : 0 < l) (hβ : Tendsto β atTop (𝓝 α))
    (hr : ∀ᶠ n in atTop, ∀ x ∈ Icc l M,
      Phase.Regular (actualFactors t (d n) (r n)).U x ∧
      Phase.Regular (actualFactors t (d n) (r n)).Z x ∧
      Phase.Regular (actualFactors t (d n) (r n)).W x)
    (hU : TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (actualFactors t (d n) (r n)).U)
      (limitU t) atTop (Icc l M))
    (hZ : TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (actualFactors t (d n) (r n)).Z)
      (limitZ t) atTop (Icc l M))
    (hW : TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (actualFactors t (d n) (r n)).W)
      (limitW t) atTop (Icc l M)) :
    Limits t (fun n => actualFactors t (d n) (r n)) (Icc l M) := by
  have ht : Continuous (tAngle t) := by unfold tAngle evalAngle; fun_prop
  have hg : Continuous (gAngle t) := by unfold gAngle evalAngle; fun_prop
  refine limits_of_fusion (θ:=tAngle t ∘ β) (ψ:=gAngle t ∘ β) hl ?_ ?_
    (fun n => actualFactors_T t (d n) (r n)) (fun n => actualFactors_G t (d n) (r n)) hr hU hZ hW
  · rw [← tAngle_eq]
    exact (ht.tendsto α).comp hβ
  · rw [← gAngle_eq]
    exact (hg.tendsto α).comp hβ

end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_assignment.md (1), (5), (6) for a sequence
of actual characters. The counted functions are explicitly the
shifted polynomials. Compact contours and the local estimates
for the three finite transfer eigenvalues remain hypotheses. -/
noncomputable section
open Set Filter Real MeasureTheory Polynomial Metric
open scoped Topology
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian
open Fusion Contour Contour.Extension Assignment Phase Rouche Harmonic
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α c l M r C δ B : ℝ} {β : ℕ → ℝ} {j : ℕ}
  (d : ∀ n, Step65.Physical.Data n (β n)) (w : ∀ n, Word n)

def polynomials (n : ℕ) := Q n ((d n).w (w n))

def sampleFactors (t : Contour.Extension α) (n : ℕ) := actualFactors t (d n) (w n)

theorem sample_roots (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n))
    (ho : ∀ᵐ x : ℝ, AdjacentOrders d w x α) :
    Tendsto (fun n => empirical n (lifts (polynomials d w n))) atTop (𝓝 (irrationalMeasure hα hi)) := by
  obtain ⟨ν,hν,h⟩ := Step65.Station.roots_of_orders d w hα hi hβ hm hi' hc ht ho
  have he : ν = irrationalMeasure hα hi := FiniteMeasure.toMeasure_injective hν
  rw [←he]
  exact h

/-- On an actual component we compare the two shifted polynomial
counts and locate the members when the difference is positive.
The statement is uniform in the contour K satisfying the indicated
boundary and strip conditions. -/
def ActualCounts (t : Contour.Extension α) (n : ℕ) (K : Set ℂ) (l M A : ℝ) : Prop :=
  let P := polynomials d w n
  let Ψ := (sampleFactors d w t n).psi
  let e := t.u+t.v
  let k := (count (fun z => 1+Ψ z) K).toNat
  let q (i : ℕ) := (count (vertices t n P (β n) i) K).toNat
  q (e+1) ≤ q e ∧ q e ≤ q (e+1)+k ∧
    ((∀ z ∈ K, ∀ y ∈ K, dist z y ≤ A*n*minRadius n) →
      k ≤ 1 ∧ (q (e+1) < q e → ∃ x ∈ Icc l M,
        Booking.Numbered (realPhase t.σ n l Ψ) n x ∧
        ∀ k : ℕ, 0 < k → k ≤ t.u → ∃ z ∈ K,
          P.eval (Phase.X (z + memberAngle t (β n) k*Complex.I)) = 0 ∧
          dist (z + memberAngle t (β n) k*Complex.I)
            ((x:ℂ) + memberAngle t (β n) k*Complex.I) ≤ assignmentError n))

theorem sample_components (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n))
    (ho : ∀ᵐ x : ℝ, AdjacentOrders d w x α)
    (horder : Angular.StrictComparison (candidate α) α)
    (hl : 0 < l) (hM : l ≤ M) (hr : 0 < r) (hC : 0 < C) (hδ : 0 < δ) (A : ℝ)
    (hB : 0 ≤ B)
    (h : Limits (atRow hα hi j) (sampleFactors d w (atRow hα hi j)) (Icc l M))
    (hd : let t := atRow hα hi j
      let F := sampleFactors d w t
      ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, ∀ z ∈ ball (a:ℂ) r,
        AnalyticAt ℂ (F n).psi z ∧ (F n).psi z ≠ 0 ∧ ‖Phase.scale t.σ n (logDeriv (F n).psi z)‖ ≤ C)
    (hinv : let F := sampleFactors d w (atRow hα hi j)
      ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M,
        ‖inversion ((F n).U a) ((F n).T a)-1‖ ≤ B*fusionError n ∧
        ‖inversion ((F n).Z a) ((F n).G a)-1‖ ≤ B*fusionError n) :
    let t := atRow hα hi j
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      ∀ K : Set ℂ, IsCompact K →
      (∀ z ∈ K, z.re ∈ Icc (l+δ) (M-δ) ∧ |z.im| < ρ) →
      (∀ z ∈ frontier K, ∀ i ≤ t.u+2*t.v,
        Usable (lifts (polynomials d w n)) n R z.re (β n)
          (base t (β n) z.im + (i:ℤ) • turn (β n))) →
      (∀ y ∈ frontier K, ∀ z : ℂ, 1+(sampleFactors d w t n).psi z = 0 → minRadius n ≤ dist z y) →
        ActualCounts d w t n K l M A := by
  let t := atRow hα hi j
  have hw := sample_roots d w hα hi hβ hm hi' hc ht ho
  have hp (n : ℕ) : (polynomials d w n).Monic := (Q_leading _ _).1
  obtain ⟨ρ,hρ,hcomp⟩ := physical_components hα hi hl hM hr hC hδ A hB hp hβ hw horder h hd hinv
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hcomp] with R hR
  filter_upwards [hR] with n hn K hK hloc hu hsep
  have hx (z : ℂ) (hz : z ∈ K) : z.re ≠ 0 := by
    have hb := (hloc z hz).1.1
    linarith
  have hreg (z : ℂ) (hz : z ∈ frontier K) :
      bandRegular t n (polynomials d w n) (β n) z :=
    regular_of_usable (hx z (hK.isClosed.frontier_subset hz)) (hp n).ne_zero (hu z hz)
  let D := physicalSegment t (d n) (hm n) (hi' n) (w n) hK hx hreg
  have heq (z : ℂ) (hz : z ∈ frontier K) :
      D.psi t.v (t.u+t.v) z = (sampleFactors d w t n).psi z :=
    physicalSegment_psi t (d n) (hm n) (hi' n) (w n) hK hx hreg
      (hK.isClosed.frontier_subset hz)
  exact hn K D (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hloc hu heq hsep

end XXZ.Step70.Angles.Potential
end
