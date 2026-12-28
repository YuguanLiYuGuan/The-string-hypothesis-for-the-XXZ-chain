import Mathlib
import XXZ.Step33Weight

/-! A local comparison on a common parameter disc. The factorization and
the branch multiplicities remain explicit inputs. -/
noncomputable section
open Module LinearMap Filter Topology Finset
namespace XXZ.Step33
open Step22

/-- A germ with a specified first nonzero power. -/
def Leading (f : ℂ → ℂ) (k : ℕ) : Prop :=
  ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ t in 𝓝 0, f t = t^k * u t

theorem Leading.mul {f g : ℂ → ℂ} {k m : ℕ} (hf : Leading f k) (hg : Leading g m) :
    Leading (fun t => f t * g t) (k+m) := by
  obtain ⟨u,hu,nu,eu⟩ := hf
  obtain ⟨v,hv,nv,ev⟩ := hg
  refine ⟨_, hu.mul hv, mul_ne_zero nu nv, ?_⟩
  filter_upwards [eu,ev] with t ht ht'
  rw [ht,ht',pow_add]
  simp only [Pi.mul_apply]
  ring

theorem leading_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (k : ι → ℕ)
    (h : ∀ i, Leading (f i) (k i)) :
    Leading (fun t => ∏ i ∈ s, f i t) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sum_empty]
    exact ⟨fun _ => 1,analyticAt_const,one_ne_zero,by simp⟩
  | @insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact (h i).mul ih

/-- Pull the determinant back by z=a+t^r. A lower bound g on the
downstairs order remains valid after dividing the upstairs order by r. -/
theorem pullback_bound {a : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f a)
    {g r m : ℕ} (hr : 0 < r) (hg : (g : ℕ∞) ≤ analyticOrderAt f a)
    (h : Leading (fun t => f (a+t^r)) (r*m)) : g ≤ m := by
  let p := fun t : ℂ => a+t^r
  have hp : AnalyticAt ℂ p 0 := analyticAt_const.add (analyticAt_id.pow _)
  have ep : p 0 = a := by simp [p,hr.ne']
  have hf' : AnalyticAt ℂ (fun t => f (p t)) 0 :=
    (show AnalyticAt ℂ f (p 0) by rwa [ep]).comp hp
  obtain ⟨v,hv,nv,ev⟩ := h
  have hm : analyticOrderAt (fun t => f (p t)) 0 = (↑(r*m) : ℕ∞) :=
    hf'.analyticOrderAt_eq_natCast.mpr ⟨v,hv,nv,by simpa [p] using ev⟩
  obtain ⟨u,hu,eu⟩ := (natCast_le_analyticOrderAt hf).mp hg
  have hl : (↑(r*g) : ℕ∞) ≤ analyticOrderAt (fun t => f (p t)) 0 := by
    refine (natCast_le_analyticOrderAt hf').mpr
      ⟨_,(show AnalyticAt ℂ u (p 0) by rwa [ep]).comp hp,?_⟩
    have tp : Tendsto p (𝓝 0) (𝓝 a) := ep ▸ hp.continuousAt
    filter_upwards [tp.eventually eu] with t ht
    simpa [p,pow_mul] using ht
  rw [hm] at hl
  exact Nat.le_of_mul_le_mul_left (ENat.coe_le_coe.mp hl) hr

/-- Original unformalized input at a finite parameter and energy.
h is the ramification index, k = min(h,ord(e-e₀)), q = r/h.
The h conjugate factors are on the same disc z=a+t^r.
The remaining energies give a unit. -/
structure LocalData (n : ℕ) (a e : ℂ) where
  d : ℕ
  h : Fin d → ℕ
  k : Fin d → ℕ
  q : Fin d → ℕ
  r : ℕ
  c : ℂ
  pos : 0 < r
  cover : ∀ i, h i * q i = r
  trunc : ∀ i, k i ≤ h i
  degree : ∑ i, h i = multiplicity (op n a) e
  factor : (i : Fin d) → Fin (h i) → ℂ → ℂ
  first : ∀ i j, Leading (factor i j) (q i * k i)
  other : ℂ → ℂ
  unit : Leading other 0
  split : ∀ᶠ t in 𝓝 0, (line n a e c (a+t^r)).det =
    other t * ∏ i, ∏ j, factor i j t

namespace LocalData
variable {n : ℕ} {a e : ℂ} (b : LocalData n a e)

def poles : ℕ := ∑ i, (b.h i - b.k i)

theorem leading_line :
    Leading (fun t => (line n a e b.c (a+t^b.r)).det) (b.r * ∑ i, b.k i) := by
  have hi (i) : Leading (fun t => ∏ j, b.factor i j t) (b.r * b.k i) := by
    have hh := leading_prod univ (b.factor i) (fun _ => b.q i * b.k i) (b.first i)
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc,b.cover] using hh
  have ht := b.unit.mul (leading_prod univ _ _ hi)
  rw [zero_add, ← Finset.mul_sum] at ht
  obtain ⟨u,hu,nu,eu⟩ := ht
  exact ⟨u,hu,nu,(b.split.and eu).mono fun _ h => h.1.trans h.2⟩

theorem poles_le_weight : b.poles ≤ weight (op n a) e := by
  have hg : finrank ℂ (ker (shift (op n a) e)) ≤ ∑ i, b.k i :=
    pullback_bound (analytic_det (line_analytic n a e b.c)) b.pos
      (line_nullity_le n a e b.c) b.leading_line
  rw [poles, Finset.sum_tsub_distrib _ (fun i _ => b.trunc i), b.degree]
  exact Nat.sub_le_sub_left hg _

end LocalData

/-- Include every finite pole above the chosen parameters, grouped by
energy. Different points over a repeated energy stay separate. -/
structure LocalFamily (n : ℕ) where
  points : Finset ℂ
  data : ∀ a ∈ points, ∀ e ∈ energies (op n a), LocalData n a e

def LocalFamily.degree {n : ℕ} (b : LocalFamily n) : ℕ :=
  ∑ a ∈ b.points.attach, ∑ e ∈ (energies (op n a)).attach,
    (b.data a a.property e e.property).poles

theorem LocalFamily.degree_le_total {n : ℕ} (b : LocalFamily n) :
    b.degree ≤ weightedTotal n := by
  apply le_trans _ (sum_le_total n b.points)
  rw [← b.points.sum_attach]
  apply sum_le_sum
  intro a _
  rw [weightedAt, ← (energies (op n a)).sum_attach]
  exact sum_le_sum fun e _ => (b.data a a.property e e.property).poles_le_weight

end XXZ.Step33
