import AnnalsGibbs.LimitVIIAnalytic

/-! Adjoint and commutator identities continue independently of the
TQ equation. Conjugating the scale as well gives a holomorphic left
hand side. On the imaginary axis we then use evenness in the scale. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
set_option maxHeartbeats 850000
variable {L M : ℕ} {l : List (Fin L)}

theorem row_even (l : List (Fin L)) (z η u : ℂ) :
    row l (-z) η u = row l z η u := by simp only [row,site,s_even]

theorem per_even (M : ℕ) (l : List (Fin L)) (z η w u : ℂ) :
    per M l (-z) η w u = per M l z η w u := by simp only [per,row_even]

theorem op_even (M : ℕ) (l : List (Fin L)) (z η p q u : ℂ) :
    op M l (-z) η p q u = op M l z η p q u := by simp only [op,diag,row_even,b,s_even,c_even]

theorem continue_commute {J : Type} [Fintype J] {T : ℂ → ℂ → Matrix J J ℂ}
    (ha : ∀ z u i j, AnalyticAt ℂ (fun t => T t u i j) z)
    (h : ∀ z, z ≠ 0 → ∀ u v, Commute (T z u) (T z v)) (z u v : ℂ) :
    Commute (T z u) (T z v) := by
  by_cases hz : z = 0
  · subst z
    change T 0 u * T 0 v = T 0 v * T 0 u
    ext i j
    have ht (a d : ℂ) : AnalyticAt ℂ (fun t => (T t a * T t d) i j) 0 := by
      simp only [Matrix.mul_apply]
      exact Finset.analyticAt_fun_sum Finset.univ
        (fun k _ => (ha 0 a i k).mul (ha 0 d k j))
    refine tendsto_nhds_unique_of_eventuallyEq
      ((ht u v).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))
      ((ht v u).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [(h t ht' u v).eq]
  exact h z hz u v

theorem per_commute (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (z η w u v : ℂ) :
    Commute (per M l z η w u) (per M l z η w v) := by
  refine continue_commute (T := fun t => per M l t η w) (per_z l η w) ?_ z u v
  intro t ht a d
  rw [per_scale ht,per_scale ht]
  exact ((periodic_commute M hl hall _ _ _ _ _).smul_left _).smul_right _

theorem op_commute (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (z η p q u v : ℂ) :
    Commute (op M l z η p q u) (op M l z η p q v) := by
  refine continue_commute (T := fun t => op M l t η p q) (op_z l η p q) ?_ z u v
  intro t ht a d
  rw [op_scale ht,op_scale ht]
  exact ((Open.transfer_commute M hl hall _ _ _ _ _ _).smul_left _).smul_right _

theorem per_real_scale (M : ℕ) (hl : l.Nodup) (a φ r : ℝ) (hr : r ≠ 0) (u : ℂ) :
    (per M l r (I*a) (twist φ) (conj u - I*a))ᴴ =
      (twist φ)⁻¹ • per M l r (I*a) (twist φ) u := by
  have hr' := ofReal_ne_zero.mpr hr
  have hη : (r:ℂ) * (I*a) = I * ((r*a:ℝ):ℂ) := by rw [ofReal_mul,mul_left_comm]
  rw [per_scale hr',per_scale hr',conjTranspose_smul,← starRingEnd_apply,
    map_pow,map_inv₀,conj_ofReal,mul_sub,hη,← show conj ((r:ℂ)*u) = (r:ℂ) * conj u by simp,
    adjoint hl M (r*a) φ,smul_comm]

theorem op_real_scale (M : ℕ) (hl : l.Nodup) {η p q : ℂ} (he : conj η = -η)
    (hp : conj p = -p) (hq : conj q = -q) (r : ℝ) (hr : r ≠ 0) (u : ℂ) :
    (op M l r η p q (conj u - η))ᴴ = op M l r η p q u := by
  have hr' := ofReal_ne_zero.mpr hr
  have he' : conj ((r:ℂ) * η) = -((r:ℂ) * η) := by simp [he]
  have hp' : conj (p * (r:ℂ)⁻¹) = -(p * (r:ℂ)⁻¹) := by simp [hp]
  have hq' : conj (q * (r:ℂ)⁻¹) = -(q * (r:ℂ)⁻¹) := by simp [hq]
  rw [op_scale hr',op_scale hr',conjTranspose_smul,← starRingEnd_apply,map_pow,
    map_inv₀,conj_ofReal,mul_sub,← show conj ((r:ℂ)*u) = (r:ℂ) * conj u by simp,
    Open.adjoint hl he' hp' hq']

variable {z : ℂ}

/-- Real or purely imaginary scale. The values 0 and i are both included. -/
theorem per_adjoint (M : ℕ) (hl : l.Nodup) (hz : conj z = z ∨ conj z = -z) (a φ : ℝ)
    (u : ℂ) : (per M l z (I*a) (twist φ) (conj u - I*a))ᴴ =
      (twist φ)⁻¹ • per M l z (I*a) (twist φ) u := by
  ext i j
  have h := continue_adjoint
    (fun t => per_z l (I*a) (twist φ) t (conj u - I*a) j i)
    (fun t => (analyticAt_const (v := (twist φ)⁻¹)).mul (per_z l (I*a) (twist φ) t u i j))
    (fun r hr => congrArg (fun A => A i j) (per_real_scale M hl a φ r hr u)) z
  rcases hz with h'|h'
  · rw [h'] at h; exact h
  · rw [h',per_even] at h; exact h

theorem op_adjoint (M : ℕ) (hl : l.Nodup) (hz : conj z = z ∨ conj z = -z)
    {η p q : ℂ} (he : conj η = -η) (hp : conj p = -p) (hq : conj q = -q)
    (u : ℂ) : (op M l z η p q (conj u - η))ᴴ = op M l z η p q u := by
  ext i j
  have h := continue_adjoint (fun t => op_z l η p q t (conj u - η) j i)
    (fun t => op_z l η p q t u i j)
    (fun r hr => congrArg (fun A => A i j) (op_real_scale M hl he hp hq r hr u)) z
  rcases hz with h'|h'
  · rw [h'] at h; exact h
  · rw [h',op_even] at h; exact h

#print axioms row_even
#print axioms per_even
#print axioms op_even
#print axioms continue_commute
#print axioms per_commute
#print axioms op_commute
#print axioms per_real_scale
#print axioms op_real_scale
#print axioms per_adjoint
#print axioms op_adjoint
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
end
