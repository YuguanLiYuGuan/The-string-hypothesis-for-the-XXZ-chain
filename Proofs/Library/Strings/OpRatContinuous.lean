import StringsIX.OpRatEdges

/-! The two separate continuity arguments needed at the rational
point. The matrix limit keeps v fixed. Uniform bounds for the
boundary weights fix z = 0 and allow v to range over a compact set. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
open Matrix Complex Finset Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1150000
variable (e : RatEnds) {v : ℂ} {T : Type} [TopologicalSpace T]

private theorem prod_at {x : T} {f : ℕ → T → ℂ} (m : ℕ)
    (h : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∏ i ∈ range m, f i y) x :=
  tendsto_finsetProd _ (fun i _ => h i)

theorem bZ_at (g : ℝ) (v : ℂ) : ContinuousAt (fun z => e.bZ z g v) 0 := by
  unfold bZ Q.boundary
  exact (Limit.c_analytic _ _).continuousAt.sub
    ((continuousAt_const.mul (Limit.s_analytic _ _).continuousAt).div
      (Limit.s_analytic _ _).continuousAt (by simp [Limit.s_zero,I_ne_zero]))

theorem BZ_at (v : ℂ) : ContinuousAt (fun z => e.BZ z v) 0 :=
  (e.bZ_at e.plus v).mul (e.bZ_at e.minus v)

section
variable {Z V : T → ℂ} {x : T} (hz : Z x = 0) (hv : (V x).re ≠ 0)
  (hp : ∀ g j, ContinuousAt (fun y => e.bZ (Z y) g (e.u (V y) j)) x)
  (hm : ∀ g j, ContinuousAt (fun y => e.bZ (Z y) g (-e.u (V y) j)) x)
include hz hv hp hm

private theorem r_at (j : ℕ) : ContinuousAt (fun y => e.rZ (Z y) (V y) j) x := by
  unfold rZ
  refine prod_at j fun k => ?_
  exact ((hp e.plus k).mul (hp e.minus k)).div ((hm e.plus k).mul (hm e.minus k))
    (by rw [hz]; exact e.reflected_ne hv k)

private theorem coeff_at (j : ℕ)
    (hs : ContinuousAt (fun y => Limit.s (Z y) (2*e.u (V y) j)) x) :
    ContinuousAt (fun y => e.coeffZ (Z y) (V y) j) x := by
  unfold coeffZ
  exact ((e.r_at hz hv hp hm j).mul hs).div ((hm e.plus j).mul (hm e.minus j))
    (by rw [hz]; exact e.reflected_ne hv j)

private theorem weight_at (i m : ℕ) (a b : Fin (m+1))
    (hs : ContinuousAt (fun y => Limit.s (Z y) (2*e.u (V y) i + m*I)) x) :
    ContinuousAt (fun y => e.weightZ (Z y) (V y) i m a b) x := by
  have hn (g : ℝ) (j : ℕ) : e.bZ (Z x) g (e.u (V x) j) ≠ 0 := by
    rw [hz]
    exact e.b_ne g (by rwa [e.u_re])
  have ht : ContinuousAt (fun y => e.prefactorZ (Z y) (V y) i m) x := by
    unfold prefactorZ
    refine (((e.r_at hz hv hp hm i).mul hs).mul (prod_at m fun l =>
      (hp e.minus (i+l)).mul (hp e.plus (i+l+1)))).div
        (prod_at (m+1) fun l => (hm e.plus (i+l)).mul (hm e.minus (i+l))) ?_
    rw [hz]
    exact prod_ne_zero_iff.mpr fun l _ => e.reflected_ne hv (i+l)
  unfold weightZ outerZ innerZ
  exact (ht.mul (prod_at a.val fun k =>
    (hm e.plus (i+(m-k))).div (hp e.plus (i+k+1)) (hn _ _))).mul
    (prod_at b.val fun k =>
      (hm e.minus (i+k)).div (hp e.minus (i+(m-1-k))) (hn _ _))
end

theorem coeffZ_at (hv : v.re ≠ 0) (j : ℕ) : ContinuousAt (fun z => e.coeffZ z v j) 0 :=
  e.coeff_at (Z:=id) (V:=fun _ => v) rfl hv
    (fun g _ => e.bZ_at g _) (fun g _ => e.bZ_at g _) j (Limit.s_analytic _ _).continuousAt

theorem weightZ_at (hv : v.re ≠ 0) (i m : ℕ) (a b : Fin (m+1)) :
    ContinuousAt (fun z => e.weightZ z v i m a b) 0 :=
  e.weight_at (Z:=id) (V:=fun _ => v) rfl hv
    (fun g _ => e.bZ_at g _) (fun g _ => e.bZ_at g _) i m a b (Limit.s_analytic _ _).continuousAt

theorem fusedZ_at (hv : v.re ≠ 0) (L i m : ℕ) : ContinuousAt (fun z => e.fusedZ z L v i m) 0 :=
  transferZ_cont L (e.u v i) (a:=fun z => e.weightZ z v i m) (e.weightZ_at hv i m)

theorem edgeZ_at (hv : v.re ≠ 0) (L j : ℕ) : ContinuousAt (fun z => e.edgeZ z L v j) 0 :=
  (e.coeffZ_at hv j).mul ((Limit.s_analytic _ _).continuousAt.pow _)

theorem lowerZ_at (hv : v.re ≠ 0) (L j : ℕ) : ContinuousAt (fun z => e.lowerZ z L v j) 0 := by
  unfold lowerZ
  exact (((Limit.s_analytic _ _).continuousAt.mul (e.BZ_at _)).mul
    ((Limit.s_analytic _ _).continuousAt.pow _)).div
    (Limit.s_analytic _ _).continuousAt (by rw [Limit.s_zero]; exact e.pivot_ne hv j)

theorem upperZ_at (hv : v.re ≠ 0) (L j : ℕ) : ContinuousAt (fun z => e.upperZ z L v j) 0 := by
  unfold upperZ
  exact (((Limit.s_analytic _ _).continuousAt.mul (e.BZ_at _)).mul
    ((Limit.s_analytic _ _).continuousAt.pow _)).div
    (Limit.s_analytic _ _).continuousAt (by rw [Limit.s_zero]; exact e.pivot_ne hv j)

theorem basicZ_at (L : ℕ) (v : ℂ) : ContinuousAt (fun z => e.basicZ z L v) 0 := by
  have hr (l : List (Fin L)) (a b : Bool) :
      ContinuousAt (fun z => spinMatrix (Limit.row l z I v a b)) 0 := by
    apply Continuous.continuousAt
    apply continuous_matrix
    intro i j
    exact continuous_iff_continuousAt.mpr fun _ => (Limit.row_analytic (z:=id)
      (u:=fun _ => v) (Limit.s_analytic _ _) (Limit.s_analytic _ _)
      (Limit.s_analytic _ _) l a b _ _).continuousAt
  have hb (g : ℝ) (u : ℂ) : ContinuousAt (fun z => Limit.b z (Limit.ratio z 1 g) u) 0 := by
    simp only [Limit.b_ratio,ofReal_one,mul_one]
    exact e.bZ_at g u
  have hd (a : Bool) : ContinuousAt (fun z =>
      spinMatrix (Limit.diag (List.finRange L) z I (Limit.ratio z 1 e.minus) v a)) 0 := by
    simp only [Limit.diag,spin_add,spin_smul,spin_mul]
    exact ((hb _ _).smul ((hr _ _ _).mul (hr _ _ _))).add
      ((hb _ _).smul ((hr _ _ _).mul (hr _ _ _)))
  simp only [basicZ,Limit.opFull,spin_add,spin_smul]
  exact ((hb _ _).smul (hd false)).add ((hb _ _).smul (hd true))

section
variable (V : T → ℂ) (hV : Continuous V) (hv : ∀ t, (V t).re ≠ 0)
include hV hv

theorem coeff_continuous (j : ℕ) : Continuous fun t => e.coeff (V t) j := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply e.coeff_at (Z:=fun _ => 0) (V:=V) rfl (hv x) _ _ j
  all_goals
    intros
    simp only [bZ,Q.boundary,Limit.s_zero,Limit.c_zero,id_eq,u]
    fun_prop

theorem weight_continuous (i m : ℕ) (a b : Fin (m+1)) :
    Continuous fun t => e.weight (V t) i m a b := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply e.weight_at (Z:=fun _ => 0) (V:=V) rfl (hv x) _ _ i m a b
  all_goals
    intros
    simp only [bZ,Q.boundary,Limit.s_zero,Limit.c_zero,id_eq,u]
    fun_prop
end

#print axioms coeff_continuous
#print axioms weight_continuous
#print axioms fusedZ_at
#print axioms basicZ_at
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
end
