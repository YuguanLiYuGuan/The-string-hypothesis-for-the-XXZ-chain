import XXZ.PhaseFourGAngleNodeSum

/-! Step 68, step68_density.md §3. Explicit concatenation of the two
angle lists, including the last angle which moves by 2π. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles.StringAngles

variable {α φ ψ A B σ : ℝ} {u v k : ℕ}

theorem endpoint_principal (hσ : σ = 1 ∨ σ = -1) (hA : A ∈ Ioo (0:ℝ) 1) :
    principal (π-σ*π*A) = σ*π*(1-A) := by
  have hp := mul_pos pi_pos (sub_pos.mpr hA.2)
  have hl := mul_lt_of_lt_one_right pi_pos (show 1-A < 1 by linarith [hA.1])
  rcases hσ with rfl|rfl
  · rw [one_mul,show π-π*A = π*(1-A) by ring,principal_eq
      (by rw [abs_of_pos hp]; exact hl)]
  · rw [show π - -1*π*A = -(π*(1-A))+((1:ℤ):ℝ)*(2*π) by push_cast; ring,
      principal_eq_shift (by rw [abs_neg,abs_of_pos hp]; exact hl)]
    ring

theorem endpoint_value (hσ : σ = 1 ∨ σ = -1) (hA : A ∈ Ioo (0:ℝ) 1)
    (he : φ+u*(π*α) = π-σ*π*A) (a h : ℝ) :
    nodeValue α u φ a h u = σ*π*(1-A)*a + u*h := by
  rw [nodeValue,node,show 2*(u:ℝ)-u = u by ring,he,endpoint_principal hσ hA]

theorem shift_left_nodes (hu : Interior α u φ A B)
    (hσ : σ = 1 ∨ σ = -1) (hA : A ∈ Ioo (0:ℝ) 1) (hB : 0 < B) (h : B < A)
    (hφ : φ+u*(π*α) = π-σ*π*A) (hψ : ψ+v*(π*α) = π+σ*π*B)
    {m n : ℤ} (hm : φ = π*m) (hn : ψ = π*n) (hk : k ≤ u) (a x : ℝ) :
    nodeValue α (u+v) (φ+ψ-π) a x k =
      nodeValue α u φ a x k - (σ*π*B*a+v*x) := by
  have he : φ+u*(π*α) = π-π*A ∨ φ+u*(π*α) = π+π*A := by
    rw [hφ]
    rcases hσ with rfl|rfl <;> simp
  have hb := node_bound hu hA hB he hm hk
  have hh : |principal (node α u φ k) + -(σ*π*B)| < π := by
    refine (abs_add_le _ _).trans_lt ?_
    have hh : |-(σ*π*B)| = π*B := by
      rw [abs_neg,abs_mul,abs_mul,abs_of_pos pi_pos,abs_of_pos hB]
      rcases hσ with rfl|rfl <;> simp
    rw [hh]
    linarith [mul_lt_mul_of_pos_left h pi_pos]
  rw [nodeValue,nodeValue,nextNode_left _ _ _ _ _ _ hψ hn,principal_translate _ _ _ hh,
    Nat.cast_add]
  ring

theorem shift_right_nodes (hv : Interior α v ψ B A)
    (hσ : σ = 1 ∨ σ = -1) (hA : 0 < A) (hB : B ∈ Ioo (0:ℝ) 1) (hAB : A+B ≤ 1)
    (hφ : φ+u*(π*α) = π-σ*π*A) (hψ : ψ+v*(π*α) = π+σ*π*B)
    {n : ℤ} (hn : ψ = π*n) (hk : k < v) (a x : ℝ) :
    nodeValue α (u+v) (φ+ψ-π) a x (u+k) =
      nodeValue α v ψ a x k - (σ*π*A*a-u*x) := by
  have hl : π*(1-B-A) < π := mul_lt_of_lt_one_right pi_pos (by linarith [hB.1])
  have hh : |principal (node α v ψ k) + -(σ*π*A)| < π := by
    rcases Nat.eq_zero_or_pos k with rfl|h0
    · have ht : node α v ψ 0 = -(π+σ*π*B)+n*(2*π) := by
        rw [node]; push_cast; linarith
      have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl|rfl <;> simp
      have ht' : principal (π+σ*π*B) = -σ*π*(1-B) := by
        rw [show π+σ*π*B = π - -σ*π*B by ring,endpoint_principal hσ' hB]
      have hp := mul_pos pi_pos (sub_pos.mpr hB.2)
      have hq : |principal (π+σ*π*B)| < π := by
        rw [ht',mul_assoc (-σ),abs_mul,abs_neg,abs_of_pos hp]
        have h1 : |σ| = 1 := by rcases hσ with rfl|rfl <;> simp
        rw [h1,one_mul]
        exact mul_lt_of_lt_one_right pi_pos (by linarith [hB.1])
      rw [ht,principal_flip hq,ht',show -(-σ*π*(1-B)) + -(σ*π*A) =
        σ*(π*(1-B-A)) by ring,abs_mul,abs_of_nonneg (mul_nonneg pi_pos.le
          (show 0 ≤ 1-B-A by linarith))]
      have h1 : |σ| = 1 := by rcases hσ with rfl|rfl <;> simp
      rw [h1,one_mul]
      exact hl
    · exact (interior_bound hσ hA (hv k h0 hk)).trans_lt hl
  rw [nodeValue,nodeValue,nextNode_right _ _ _ _ _ _ hφ,principal_translate _ _ _ hh,
    Nat.cast_add,Nat.cast_add]
  ring

theorem shift_right_last (hσ : σ = 1 ∨ σ = -1) (hA : A ∈ Ioo (0:ℝ) 1)
    (hB : B ∈ Ioo (0:ℝ) 1) (h : B < A)
    (hφ : φ+u*(π*α) = π-σ*π*A) (hψ : ψ+v*(π*α) = π+σ*π*B) (a x : ℝ) :
    cosh (nodeValue α (u+v) (φ+ψ-π) a x (u+v)) -
      cosh (nodeValue α v ψ a x v - (σ*π*A*a-u*x)) =
    -2 * sinh (π*a) * sinh (π*(A-B)*a - σ*(u+v)*x) := by
  have hc : A-B ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr h,by linarith [hA.2,hB.1]⟩
  have he : φ+ψ-π+((u+v:ℕ):ℝ)*(π*α) = π-σ*π*(A-B) := by push_cast; linarith
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl|rfl <;> simp
  rw [endpoint_value hσ hc he,endpoint_value hσ' hB (show ψ+v*(π*α) = π - -σ*π*B by
    rw [hψ]; ring),Nat.cast_add]
  let c := π*(A-B)*a - σ*(u+v)*x
  have h1 : σ*π*(1-(A-B))*a + (u+v)*x = σ*(π*a-c) := by
    unfold c
    rcases hσ with rfl|rfl <;> ring
  have h2 : -σ*π*(1-B)*a + v*x - (σ*π*A*a-u*x) = -σ*(π*a+c) := by
    unfold c
    rcases hσ with rfl|rfl <;> ring
  rw [h1,h2]
  have hz (y : ℝ) : cosh (σ*y) = cosh y := by rcases hσ with rfl|rfl <;> simp
  rw [neg_mul,cosh_neg,hz,hz,cosh_sub,cosh_add]
  unfold c
  ring

theorem nodeSum_concat (hu : Interior α u φ A B) (hv : Interior α v ψ B A) (hv0 : 0 < v)
    (hσ : σ = 1 ∨ σ = -1) (hA : A ∈ Ioo (0:ℝ) 1) (hB : B ∈ Ioo (0:ℝ) 1)
    (hAB : A+B ≤ 1) (h : B < A)
    (hφ : φ+u*(π*α) = π-σ*π*A) (hψ : ψ+v*(π*α) = π+σ*π*B)
    {m n : ℤ} (hm : φ = π*m) (hn : ψ = π*n) (a x : ℝ) :
    nodeSum α (u+v) (φ+ψ-π) a x =
      cosh (σ*π*B*a+v*x) * nodeSum α u φ a x + cosh (σ*π*A*a-u*x) * nodeSum α v ψ a x -
        2 * sinh (π*a) * sinh (π*(A-B)*a - σ*(u+v)*x) := by
  let F (k : ℕ) := cosh (nodeValue α (u+v) (φ+ψ-π) a x k)
  let G (k : ℕ) := cosh (nodeValue α u φ a x k - (σ*π*B*a+v*x))
  let H (k : ℕ) := cosh (nodeValue α v ψ a x k - (σ*π*A*a-u*x))
  have h1 : edgeSum u F = edgeSum u G := edgeSum_congr fun k hk =>
    congrArg cosh (shift_left_nodes hu hσ hA hB.1 h hφ hψ hm hn hk a x)
  have h2 : edgeSum v (fun k => F (u+k)) = edgeSum v H + (F (u+v) - H v) :=
    edgeSum_end hv0 fun k hk =>
      congrArg cosh (shift_right_nodes hv hσ hA.1 hB hAB hφ hψ hn hk a x)
  have h3 : F (u+v)-H v = -2 * sinh (π*a) * sinh (π*(A-B)*a - σ*(u+v)*x) :=
    shift_right_last hσ hA hB h hφ hψ a x
  have h4 : φ+u*(π*α) = π-π*A ∨ φ+u*(π*α) = π+π*A := by
    rw [hφ]; rcases hσ with rfl|rfl <;> simp
  have h5 : ψ+v*(π*α) = π-π*B ∨ ψ+v*(π*α) = π+π*B := by
    rw [hψ]; rcases hσ with rfl|rfl <;> simp [sub_eq_add_neg]
  change edgeSum (u+v) F = _
  rw [edgeSum_join,h1,h2,h3]
  unfold G H
  rw [hu.cosh_shift hA hB.1 h4 hm,hv.cosh_shift hB hA.1 h5 hn]
  ring

end XXZ.Step70.Angles.StringAngles
