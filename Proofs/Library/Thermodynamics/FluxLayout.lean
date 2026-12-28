import XXZ.PhaseFourFluxRowsLimit

/-! Two limiting operations in (15). First n tends to infinity at fixed
cutoff, then the cutoff is removed after passing to the product measure. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
variable {l M : ℝ} {n : ℕ → ℕ} {S T : ℕ → Finset ℝ} {μ ν : Measure ℝ}

variable {α C : ℝ} {k : ℕ} {R : ℕ → DetRow} {τ : ℕ → Measure ℝ}
  {Y : ℕ → ℕ → Finset ℝ}
open scoped BigOperators


def kernelSum (α : ℝ) (r t : DetRow) (H : ℝ → ℝ → ℝ) :=
  ∑ i ∈ Finset.range r.len, ∑ j ∈ Finset.range t.len,
    let K := fun θ => H θ (t.member α j)
    (K (r.member α i + 2*(π*α)) + K (r.member α i - 2*(π*α))) / 2 -
      K (r.endpoint α + π*α) - K (r.endpoint α - π*α)

def functional (α : ℝ) (k : ℕ) (R : ℕ → DetRow)
    (s : ℕ → ℝ) (p : ℕ → ℕ → ℝ → ℝ → ℝ) :=
  (∑ i ∈ Finset.range k, 2*(R i).len*s i) +
    ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, kernelSum α (R i) (R j) (p i j)

theorem functional_limit (α : ℝ) (R : ℕ → DetRow)
    {s : ℕ → ℕ → ℝ} {s₀ : ℕ → ℝ}
    {p : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ} {p₀ : ℕ → ℕ → ℝ → ℝ → ℝ}
    (hs : ∀ i < k, Tendsto (fun j => s j i) atTop (𝓝 (s₀ i)))
    (hp : ∀ i < k, ∀ j < k, ∀ θ ψ, Tendsto (fun h => p h i j θ ψ) atTop (𝓝 (p₀ i j θ ψ))) :
    Tendsto (fun h => functional α k R (s h) (p h)) atTop (𝓝 (functional α k R s₀ p₀)) := by
  unfold functional
  refine Tendsto.add (tendsto_finsetSum _ fun i hi => (hs _ (Finset.mem_range.mp hi)).const_mul _) ?_
  refine tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj => ?_
  have H := hp i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  unfold kernelSum
  refine tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => ?_
  exact ((((H _ _).add (H _ _)).div_const 2).sub (H _ _)).sub (H _ _)

def empirical (α : ℝ) (k : ℕ) (n : ℕ → ℕ) (R : ℕ → DetRow)
    (Y : ℕ → ℕ → Finset ℝ) (j i : ℕ) :=
  functional α k R (fun u => (∑ x ∈ Y u i, logAt ((R u).endpoint α) x)/n i)
    (fun u v θ ψ => mean2 n (Y u) (Y v) (cut j θ ψ) i)

def clipped (α : ℝ) (k : ℕ) (R : ℕ → DetRow) (τ : ℕ → Measure ℝ) (j : ℕ) :=
  functional α k R (fun u => ∫ x, logAt ((R u).endpoint α) x ∂τ u)
    (fun u v θ ψ => ∫ z, cut j θ ψ z ∂(τ u).prod (τ v))

theorem Rows.inner (h : Rows l M C k n R Y τ) (α : ℝ) (j : ℕ) :
    Tendsto (empirical α k n R Y j) atTop (𝓝 (clipped α k R τ j)) := by
  unfold empirical clipped
  exact functional_limit α R (fun u hu => mean_log (h.row u hu) _)
    (fun u hu v hv θ ψ => mean_cut (h.row u hu) (h.row v hv) j θ ψ)

theorem Rows.outer (h : Rows l M C k n R Y τ) (α : ℝ) :
    Tendsto (clipped α k R τ) atTop (𝓝 (windowIntegral α R τ)) := by
  rw [finite_window α R h.empty]
  exact functional_limit α R (k:=k)
    (s:=fun _ i => ∫ x, logAt ((R i).endpoint α) x ∂τ i)
    (s₀:=fun i => ∫ x, logAt ((R i).endpoint α) x ∂τ i)
    (p:=fun j u v θ ψ => ∫ z, cut j θ ψ z ∂(τ u).prod (τ v))
    (p₀:=fun u v θ ψ => ∫ z, logBetween θ ψ z ∂(τ u).prod (τ v))
    (fun _ _ => tendsto_const_nhds)
    (fun u hu v hv θ ψ =>
      remove (h.bound u hu) (h.bound v hv) (h.dominated u hu) (h.dominated v hv) θ ψ)

theorem Rows.compare (h : Rows l M C k n R Y τ) (α : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      |empirical α k n R Y j i - windowIntegral α R τ| < ε := by
  filter_upwards [Metric.tendsto_nhds.mp (h.outer α) _ (half_pos he)] with j hj
  filter_upwards [Metric.tendsto_nhds.mp (h.inner α j) _ (half_pos he)] with i hi
  rw [←Real.dist_eq]
  exact (dist_triangle _ (clipped α k R τ j) _).trans_lt (by linarith)

end XXZ.Step70.Volume.Slice
end

/-! Index all selected members of all selected strings once.
Both sums below include diagonal contributions *at fixed cutoff*. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
variable {l M : ℝ} {n : ℕ → ℕ} {S T : ℕ → Finset ℝ} {μ ν : Measure ℝ}

variable {α C : ℝ} {k : ℕ} {R : ℕ → DetRow} {τ : ℕ → Measure ℝ}
  {Y : ℕ → ℕ → Finset ℝ}
open scoped BigOperators

variable {N q b p a : ℕ} {w : Window N q b p a} {c : w.Chain}
  {Z : ℕ → Finset ℝ}


structure Layout (c : w.Chain) (k : ℕ) (R : ℕ → DetRow) (Z : ℕ → Finset ℝ) where
  row : Fin q → ℕ
  x : Fin q → ℝ
  headRow : ∀ i, row (c.head i) = row i
  headReal : ∀ i, x (c.head i) = x i
  sum : ∀ f : ℕ → ℕ → ℝ → ℝ, (∑ i, f (row i) (c.rank i) (x i)) =
    ∑ u ∈ Finset.range k, ∑ h ∈ Finset.range (R u).len, ∑ y ∈ Z u, f u h y

namespace Layout
variable (r : Layout c k R Z)

include r in
theorem size : q = ∑ u ∈ Finset.range k, (R u).len * (Z u).card := by
  have h := r.sum (fun _ _ _ => 1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Finset.card_range,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

theorem double (f : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ) :
    (∑ i, ∑ j, f (r.row i) (r.row j) (c.rank i) (c.rank j) (r.x i) (r.x j)) =
      ∑ u ∈ Finset.range k, ∑ v ∈ Finset.range k, ∑ h ∈ Finset.range (R u).len,
        ∑ l ∈ Finset.range (R v).len, ∑ x ∈ Z u, ∑ y ∈ Z v, f u v h l x y := by
  rw [r.sum (fun u h x => ∑ j, f u (r.row j) h (c.rank j) x (r.x j))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm (s:=Finset.range k) (t:=Finset.range (R u).len)]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp_rw [show ∀ x, (∑ j, f u (r.row j) h (c.rank j) x (r.x j)) =
    ∑ v ∈ Finset.range k, ∑ l ∈ Finset.range (R v).len, ∑ y ∈ Z v, f u v h l x y from
    fun x => r.sum (fun v l y => f u v h l x y)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def angle (α : ℝ) (i : Fin q) := (R (r.row i)).member α (c.rank i)
def start (α : ℝ) (i : Fin q) := (R (r.row i)).endpoint α
def field (α : ℝ) (j : ℕ) (i : Fin q) (θ : ℝ) :=
  ∑ h, cut j θ (r.angle α h) (r.x i,r.x h)
def A (α : ℝ) (j : ℕ) (i : Fin q) :=
  2*N * logAt (r.start α i) (r.x i) -
    r.field α j i (r.start α i + π*α) - r.field α j i (r.start α i - π*α)
def shift (α : ℝ) (j : ℕ) (i : Fin q) (e : Bool) :=
  r.field α j i (if e then r.angle α i + 2*(π*α) else r.angle α i - 2*(π*α))

theorem A_head (α : ℝ) (j : ℕ) (i : Fin q) :
    r.A α j (c.head i) = r.A α j i := by
  simp only [A,field,start,r.headRow,r.headReal]

end Layout

end XXZ.Step70.Volume.Slice
end

