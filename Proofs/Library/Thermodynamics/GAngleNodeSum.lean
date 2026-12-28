import XXZ.PhaseFourGAngleWRational

/-! Step 68, step68_density.md §3 and step69_sum_alt.md (7).
D as the sum over successive pairs of nodes. Each interior node
is counted twice. Reflection makes the shifted sum a cosh multiple. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles.StringAngles

def nodeValue (α : ℝ) (u : ℕ) (φ a h : ℝ) (k : ℕ) :=
  principal (node α u φ k)*a + (2*(k:ℝ)-u)*h

def edgeSum (u : ℕ) (F : ℕ → ℝ) := ∑ i ∈ Finset.range u, (F i + F (i+1))

def nodeSum (α : ℝ) (u : ℕ) (φ a h : ℝ) :=
  edgeSum u (fun k => cosh (nodeValue α u φ a h k))

theorem D_eq_nodeSum (α : ℝ) (r : DetRow) (a h : ℝ) :
    D α r a h = nodeSum α r.len r.phase a h := by
  unfold D members nodeSum edgeSum
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ends mode argument index nodeValue node
  push_cast
  rw [show 2*(i:ℝ)+1-r.len+1 = 2*((i:ℝ)+1)-r.len by ring,
    show 2*(i:ℝ)+1-r.len-1 = 2*(i:ℝ)-r.len by ring,add_comm]

theorem edgeSum_reflect (u : ℕ) (F : ℕ → ℝ) :
    edgeSum u (fun k => F (u-k)) = edgeSum u F := by
  unfold edgeSum
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have ht := Finset.mem_range.mp hi
  dsimp only
  rw [show u-(u-1-i) = i+1 by omega,show u-(u-1-i+1) = i by omega,add_comm]

theorem edgeSum_add (u : ℕ) (F G : ℕ → ℝ) :
    edgeSum u (fun k => F k + G k) = edgeSum u F + edgeSum u G := by
  simp only [edgeSum,Finset.sum_add_distrib]
  ring

theorem edgeSum_mul (u : ℕ) (F : ℕ → ℝ) (d : ℝ) :
    edgeSum u (fun k => d * F k) = d * edgeSum u F := by
  simp only [edgeSum,Finset.mul_sum,mul_add]

theorem edgeSum_congr {u : ℕ} {F G : ℕ → ℝ} (h : ∀ k, k ≤ u → F k = G k) :
    edgeSum u F = edgeSum u G := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have ht := Finset.mem_range.mp hi
  rw [h i ht.le,h (i+1) ht]

theorem edgeSum_join (u v : ℕ) (F : ℕ → ℝ) :
    edgeSum (u+v) F = edgeSum u F + edgeSum v (fun i => F (u+i)) := by
  rw [edgeSum,edgeSum,edgeSum,Finset.sum_range_add]
  simp only [add_assoc]

theorem edgeSum_end {u : ℕ} (hu : 0 < u) {F G : ℕ → ℝ} (h : ∀ k, k < u → F k = G k) :
    edgeSum u F = edgeSum u G + (F u - G u) := by
  cases u with
  | zero => omega
  | succ m =>
    have he : edgeSum m F = edgeSum m G := edgeSum_congr fun k hk => h k (by omega)
    have hg (L : ℕ → ℝ) : edgeSum (m+1) L = edgeSum m L + (L m + L (m+1)) := by
      rw [edgeSum,edgeSum,Finset.sum_range_succ]
    rw [hg,hg,he,h m (by omega)]
    ring

variable {α φ A B σ : ℝ} {u k : ℕ}

theorem principal_flip {θ : ℝ} (hθ : |principal θ| < π) (m : ℤ) :
    principal (-θ + m*(2*π)) = -principal θ := by
  have he : -θ + m*(2*π) =
      -principal θ + ((m-⌊(θ+π)/(2*π)⌋:ℤ):ℝ)*(2*π) := by
    rw [Int.cast_sub]
    linarith [principal_add θ]
  rw [he,principal_eq_shift (by rw [abs_neg]; exact hθ)]

theorem nodeValue_flip {m : ℤ} (hm : φ = π*m) (hk : k ≤ u)
    (hθ : |principal (node α u φ k)| < π) (a h : ℝ) :
    nodeValue α u φ a h (u-k) = -nodeValue α u φ a h k := by
  have he : node α u φ (u-k) = -(node α u φ k) + m*(2*π) := by
    unfold node
    rw [Nat.cast_sub hk,hm]
    ring
  rw [nodeValue,nodeValue,he,principal_flip hθ,Nat.cast_sub hk]
  ring

theorem edgeSum_cosh_shift (u : ℕ) (G : ℕ → ℝ)
    (he : ∀ k, k ≤ u → G (u-k) = -G k) (b : ℝ) :
    edgeSum u (fun k => cosh (G k-b)) = cosh b * edgeSum u (fun k => cosh (G k)) := by
  let F (k : ℕ) := cosh (G k-b)
  have h : edgeSum u (fun k => F k + F (u-k)) =
      edgeSum u (fun k => (2*cosh b)*cosh (G k)) := by
    refine edgeSum_congr fun k hk => ?_
    unfold F
    rw [he k hk,show -G k-b = -(G k+b) by ring,cosh_neg,cosh_sub,cosh_add]
    ring
  rw [edgeSum_add,edgeSum_reflect,edgeSum_mul] at h
  change edgeSum u F = _
  linarith

theorem Interior.cosh_shift (hi : Interior α u φ A B)
    (hA : A ∈ Ioo (0:ℝ) 1) (hB : 0 < B)
    (he : φ+u*(π*α) = π-π*A ∨ φ+u*(π*α) = π+π*A)
    {m : ℤ} (hm : φ = π*m) (a h b : ℝ) :
    edgeSum u (fun k => cosh (nodeValue α u φ a h k-b)) = cosh b * nodeSum α u φ a h := by
  apply edgeSum_cosh_shift
  intro k hk
  exact nodeValue_flip hm hk ((node_bound hi hA hB he hm hk).trans_lt
    (mul_lt_of_lt_one_right pi_pos (by linarith [hA.1]))) a h

end XXZ.Step70.Angles.StringAngles
