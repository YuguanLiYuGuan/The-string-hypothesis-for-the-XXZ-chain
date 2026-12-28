import AnnalsGibbs.DVIIIWord

/-! Adapt EndpointCut, EndpointFree, EndpointResult, EndpointContinuous and
EndpointLocal with the rational local action. Reuse the state comparisons
and the scalar quotient coordinates without any change. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Filter Finset
open Step61.Site.Fusion
open Step61.Site.Fusion.Spin (spinLift EndSpace reflected)
open Step61.Site.Fusion.Spin.Pass
open ScalarQuotient
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
open Real

section
variable {M n : ℕ} {η v : ℂ} {H : ℝ}
theorem entry_U (η v : ℂ) (p : Equiv.Perm (Fin n)) (i j : Coord (M+1)) :
    entry (M+1) η v p i j =
      U M η v p j.val.1 j.val.2 i.val.1 i.val.2 -
        if i.val.1=i.val.2 then U M η v p j.val.1 j.val.2 0 0 else 0 := by
  ext x y
  by_cases h : i.val.1 = i.val.2 <;> simp [entry,coords,unit,U,h]

theorem norm_entry (p : Equiv.Perm (Fin n))
    (hu : ∀ i j a b, ‖U M η v p i j a b‖ ≤ H) (i j : Coord (M+1)) :
    ‖entry (M+1) η v p i j‖ ≤ 2*H := by
  rw [entry_U, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (hu _ _ _ _) ?_)
  split
  · exact hu _ _ _ _
  rw [norm_zero]
  exact (norm_nonneg _).trans (hu 0 0 0 0)

theorem uniform_entry
    (hu : ∀ n (p : Equiv.Perm (Fin n)) i j a b, ‖U M η v p i j a b‖ ≤ H) :
    ∀ n (p : Equiv.Perm (Fin n)) i j, ‖entry (M+1) η v p i j‖ ≤ 2*H :=
  fun n p => norm_entry p (hu n p)

theorem local_entry {T : Type} [TopologicalSpace T] {s : T} {a w : T → ℂ}
    (hu : ∀ᶠ t in 𝓝 s, ∀ n (p : Equiv.Perm (Fin n)) i j c d, ‖U M (a t) (w t) p i j c d‖ ≤ H) :
    ∀ᶠ t in 𝓝 s, ∀ n (p : Equiv.Perm (Fin n)) i j, ‖entry (M+1) (a t) (w t) p i j‖ ≤ 2*H :=
  hu.mono fun _ ht => uniform_entry ht
#print axioms norm_entry
end

section
variable {m n d : ℕ}

/-- The first local map acts first on the input matrix. -/
theorem word_prod (m : ℕ) (η v : ℂ) (x y : Bits n) :
    word m η v x y =
      (List.ofFn (fun i => site m η v (x i) (y i))).reverse.prod := by
  induction n with
  | zero => simp [word]; rfl
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨b,y,rfl⟩ := Fin.exists_cons y
    rw [word_cons,ih,List.ofFn_succ]
    simp
    rfl

theorem action_cut (m : ℕ) (η v : ℂ) (x y : Bits (n+d)) (G : EndSpace m) :
    action m η v x y G =
      action m η v (fun i : Fin d => x (i.natAdd n)) (fun i => y (i.natAdd n))
        (action m η v (fun i : Fin n => x (i.castAdd d)) (fun i => y (i.castAdd d)) G) := by
  unfold action
  rw [word_prod,word_prod,word_prod,List.ofFn_add,List.reverse_append,List.prod_append,
    pow_add,_root_.mul_inv_rev,← smul_smul,map_smul]
  rfl

theorem entry_cut (m : ℕ) (η v : ℂ) (r : Bool) (n d : ℕ) (i j : Coord m) :
    entry m η v (order r (n+d)) i j =
      ∑ k, join r (entry m η v (order r n) k j) (entry m η v (order r d) i k) := by
  ext x y
  have h := congrFun (entry_action m η v (order r d) (last r n d x) (last r n d y)
    (action m η v (words (order r n) (first r n d x)) (words (order r n) (first r n d y))
      (unit j))) i
  simp only [Matrix.sum_apply,join,entry,Matrix.of_apply,first,last,Equiv.apply_symm_apply]
  rw [action_cut (n:=n) (d:=d)]
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,entry,first,last,Equiv.apply_symm_apply] at h
  refine h.symm.trans ?_
  exact sum_congr rfl fun k _ => mul_comm _ _

def W (M : ℕ) (η v : ℂ) (r adj : Bool) (n : ℕ) (i j : Coord (M+1)) : Physical n :=
  let A := entry (M+1) η v (order r n) i j
  if adj then Aᴴ else A

theorem split (M : ℕ) (η v : ℂ) (r adj : Bool) (n d : ℕ) (i j : Coord (M+1)) :
    W M η v r adj (n+d) i j =
      ∑ k, join r (W M η v r adj n k j) (W M η v r adj d i k) := by
  have he := entry_cut (M+1) η v r n d i j
  cases adj
  · exact he
  simp only [W,ite_true,he,conjTranspose_sum,join_adjoint]

#print axioms word_prod
#print axioms action_cut
#print axioms entry_cut
#print axioms split
end

section
variable {M n d : ℕ} {η v : ℂ} {S : State} {R : Replaced} {H C B γ : ℝ}
  {e : ℕ → ℕ → ℝ}

def peak (S : State) (M : ℕ) (η v : ℂ) (n : ℕ) :=
  univ.sup' (ScalarQuotient.labels_nonempty M) (fun z : ScalarQuotient.Labels M =>
    weighted (S n) (W M η v z.1 z.2.1 n z.2.2.1 z.2.2.2))

theorem below (S : State) (M : ℕ) (η v : ℂ) (r adj : Bool) (n : ℕ) (i j : Coord (M+1)) :
    weighted (S n) (W M η v r adj n i j) ≤ peak S M η v n :=
  le_sup' (f:=fun z : ScalarQuotient.Labels M =>
    weighted (S n) (W M η v z.1 z.2.1 n z.2.2.1 z.2.2.2)) (mem_univ (r,adj,i,j))

theorem peak_nonneg (S : State) (M : ℕ) (η v : ℂ) (n : ℕ) : 0 ≤ peak S M η v n :=
  (weighted_nonneg _ _).trans
    (below S M η v false false n (offDiagonal M) (offDiagonal M))


theorem peak_cut (hc : 0 < C) (hcut : Cut S C) (M : ℕ) (η v : ℂ) (n d : ℕ) :
    peak S M η v (n+d) ≤ ScalarQuotient.size M * C * peak S M η v n * peak S M η v d := by
  rw [peak, sup'_le_iff]
  rintro ⟨r,adj,i,j⟩ _
  rw [split,mul_assoc (ScalarQuotient.size M * C),mul_assoc (ScalarQuotient.size M),← mul_assoc C]
  apply weighted_sum
  intro k
  refine (hcut r n d _ _).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (below S M η v r adj n k j) hc.le)
    (below S M η v r adj d i k) (weighted_nonneg _ _)
    (mul_nonneg hc.le (peak_nonneg _ _ _ _ _))

def Bounded (M : ℕ) (η v : ℂ) (H : ℝ) : Prop :=
  ∀ (r adj : Bool) (n : ℕ) (i j : Coord (M+1)), ‖W M η v r adj n i j‖ ≤ H

/-- Splitting twice keeps only a normalized trace on the replaced interval.
The two exterior intervals contribute the two factors of H². -/
theorem middle_bound (hm : Middle R) (ho : Bounded M η v H)
    (hs : ∀ (p : Equiv.Perm (Fin d)) (i j : Coord (M+1)), meanSq (entry (M+1) η v p i j) ≤ B)
    (r adj : Bool) (i j : Coord (M+1)) (l k : ℕ) :
    weighted (R r l d k) (W M η v r adj (l+d+k) i j) ≤
      ScalarQuotient.size M * (ScalarQuotient.size M * (H^2 * B * H^2)) := by
  rw [split]
  apply weighted_sum
  intro u
  rw [split M η v r adj l d,join_sum]
  apply weighted_sum
  intro w
  refine (hm r l d k _ _ _).trans ?_
  have hmiddle : meanSq (W M η v r adj d u w) ≤ B := by
    cases adj
    · exact hs _ _ _
    simp only [W,ite_true,meanSq_adjoint]
    exact hs _ _ _
  have hz : 0 ≤ meanSq (W M η v r adj d u w) :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (ho r adj l w j) 2)
    hmiddle hz (sq_nonneg _)) (pow_le_pow_left₀ (norm_nonneg _) (ho r adj k i u) 2)
    (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hz.trans hmiddle))

#print axioms below
#print axioms peak_nonneg
#print axioms peak_cut
#print axioms middle_bound
end

section
variable {M n : ℕ} {η v : ℂ} {S : State} {R : Replaced} {H C B γ : ℝ}
  {e : ℕ → ℕ → ℝ}

def maximum (S : State) (M : ℕ) (η v : ℂ) (n : ℕ) := √(peak S M η v n)

theorem maximum_cut (hc : 0 < C) (hcut : Cut S C) (M : ℕ) (η v : ℂ) (n d : ℕ) :
    maximum S M η v (n+d) ≤ √(ScalarQuotient.size M * C) * maximum S M η v n * maximum S M η v d := by
  have hs : 0 ≤ ScalarQuotient.size M * C := mul_nonneg (sq_nonneg _) hc.le
  have hn := peak_nonneg S M η v n
  unfold maximum
  rw [← Real.sqrt_mul hs, ← Real.sqrt_mul (mul_nonneg hs hn)]
  exact Real.sqrt_le_sqrt (peak_cut hc hcut M η v n d)

theorem maximum_zero (hm : Middle R) (hf : Refresh S R e)
    (he : ∀ d, 0 < d → Tendsto (e d) atTop (𝓝 0))
    (hne : ∀ d n, 0 ≤ e d n) (ho : Bounded M η v H)
    (hγ : 0 < γ) (hs : ∀ d (p : Equiv.Perm (Fin d)) (i j : Coord (M+1)),
      meanSq (entry (M+1) η v p i j) ≤ B * exp (-γ*d)) :
    Tendsto (maximum S M η v) atTop (𝓝 0) := by
  let small := fun d : ℕ => ScalarQuotient.size M * (ScalarQuotient.size M * (H^2 * (B * exp (-γ*d)) * H^2))
  have ht : Tendsto (fun d : ℕ => exp (-γ*d)) atTop (𝓝 0) := by
    have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-γ)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ))
    simpa only [mul_comm (-γ),Real.exp_nat_mul] using hg
  have hb : Tendsto small atTop (𝓝 0) := by
    simpa only [small, mul_zero, zero_mul] using
      (((((ht.const_mul B).const_mul (H^2)).mul_const (H^2)).const_mul (ScalarQuotient.size M)).const_mul (ScalarQuotient.size M))
  apply tendsto_of_replacement (e:=fun d n => e d n * H^2) (fun _ => sqrt_nonneg _) hb
  · intro d hd
    simpa only [zero_mul] using (he d hd).mul_const (H^2)
  intro d hd
  filter_upwards [eventually_ge_atTop d] with n hn
  rw [Real.sq_sqrt (peak_nonneg _ _ _ _ _),peak,sup'_le_iff]
  rintro ⟨r,adj,i,j⟩ _
  refine (hf r (fun m => W M η v r adj m i j) d hd (small d)
    (middle_bound hm ho (hs d) r adj i j) n hn).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (ho r adj n i j) 2) (hne d n)) _

theorem pair_bound (h : maximum S M η v n ≤ B * exp (-γ*n)) (r : Bool)
    (i j : Coord (M+1)) :
    freeNorm S (entry (M+1) η v (order r n) i j) +
      freeNorm S (entry (M+1) η v (order r n) i j)ᴴ ≤ (2*B) * exp (-γ*n) := by
  rw [mul_assoc,two_mul]
  exact add_le_add ((Real.sqrt_le_sqrt (below S M η v r false n i j)).trans h)
    ((Real.sqrt_le_sqrt (below S M η v r true n i j)).trans h)

#print axioms maximum_cut
#print axioms maximum_zero
#print axioms pair_bound
end
end XXZ.AnnalsGibbs.Product.Rational
end
