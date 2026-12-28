import ProofSiteAdjoint
import AnnalsGibbs.LimitVIIPhysical

/-! §2, shifted rows with normalized weights. z=1, I and 0 give the
hyperbolic, trigonometric and rational weights respectively. Holomorphic
continuation is applied to the entries before imposing real fields. -/
noncomputable section
namespace XXZ.Annals55.SiteAdjoint.Scale
open Matrix Complex
open AnnalsGibbs.Q AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open scoped ComplexConjugate
set_option maxHeartbeats 850000

variable {L M : ℕ} {l : List (Fin L)} {z η p q : ℂ} {θ : Fin L → ℂ}

def row (l : List (Fin L)) (z η : ℂ) (θ : Fin L → ℂ) (u : ℂ) : Row L :=
  (l.map fun i => Limit.site i z η (u-θ i)).prod

def per (M : ℕ) (l : List (Fin L)) (z η : ℂ) (θ : Fin L → ℂ) (w u : ℂ) :
    Matrix (Sector L M) (Sector L M) ℂ :=
  let F := row l z η θ u
  (F false false + w • F true true).submatrix Subtype.val Subtype.val

def diag (l : List (Fin L)) (z η : ℂ) (θ : Fin L → ℂ) (q u : ℂ) (a : Bool) : Op L :=
  let F := row l z η θ u
  let G := row l.reverse z η (-θ) u
  Limit.b z q u • (F a false * G false a) + Limit.b z q (-u) • (F a true * G true a)

def op (M : ℕ) (l : List (Fin L)) (z η : ℂ) (θ : Fin L → ℂ) (p q u : ℂ) :
    Matrix (Sector L M) (Sector L M) ℂ :=
  (Limit.b z p (u+η) • diag l z η θ q u false +
    Limit.b z p (-u-η) • diag l z η θ q u true).submatrix Subtype.val Subtype.val

theorem zero_shift (M : ℕ) (l : List (Fin L)) (z η w p q u : ℂ) :
    per M l z η 0 w u = Limit.per M l z η w u ∧
    op M l z η 0 p q u = Limit.op M l z η p q u := by
  simp only [per,op,diag,row,neg_zero,Pi.zero_apply,sub_zero]
  exact ⟨rfl,rfl⟩

theorem row_scale (hz : z ≠ 0) (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (u : ℂ) :
    row l z η θ u = (z⁻¹)^l.length • T l (z*η) (z • θ) (z*u) := by
  induction l with
  | nil => simp [row,T_nil]
  | cons i l ih =>
    rw [show row (i::l) z η θ u = Limit.site i z η (u-θ i) * row l z η θ u by simp [row]]
    rw [Limit.site_scale hz,ih,T_cons,Pi.smul_apply,smul_eq_mul,mul_sub,smul_mul_assoc,
      mul_smul_comm,smul_smul,List.length_cons,pow_succ']

theorem per_scale (hz : z ≠ 0) (M : ℕ) (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (w u : ℂ) :
    per M l z η θ w u = (z⁻¹)^l.length • transfer M l (z*η) (z • θ) w (z*u) := by
  unfold per
  rw [row_scale hz]
  simp only [Matrix.smul_apply,smul_comm w ((z⁻¹)^l.length),← smul_add]
  rfl

theorem diag_scale (hz : z ≠ 0) (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (q u : ℂ) (a : Bool) :
    diag l z η θ q u a = (z⁻¹)^(2*l.length) •
      Open.monodromy l (z*η) (z • θ) (q*z⁻¹) (z*u) a a := by
  have h : (z⁻¹)^(2*l.length) = (z⁻¹)^l.length * (z⁻¹)^l.length := by rw [two_mul,pow_add]
  simp only [diag,row_scale hz,List.length_reverse,Matrix.smul_apply,smul_neg,
    Limit.b_scale hz,mul_neg,smul_mul_assoc,mul_smul_comm,smul_smul,h]
  cases a
  · rw [(Open.diagonal (z*η) (z • θ) (q*z⁻¹) (z*u) l).1]
    simp only [Open.back,smul_add,smul_smul]
    congr 2 <;> ring
  · rw [(Open.diagonal (z*η) (z • θ) (q*z⁻¹) (z*u) l).2]
    simp only [Open.back,smul_add,smul_smul]
    congr 2 <;> ring

theorem op_scale (hz : z ≠ 0) (M : ℕ) (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (p q u : ℂ) :
    op M l z η θ p q u = (z⁻¹)^(2*l.length) •
      Open.transfer M l (z*η) (z • θ) (p*z⁻¹) (q*z⁻¹) (z*u) := by
  simp only [op,Limit.b_scale hz,mul_neg,mul_sub,mul_add,diag_scale hz,
    smul_comm (Open.b _ _) ((z⁻¹)^(2*l.length)),← smul_add]
  rfl

theorem row_z (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (x u : ℂ)
    (a d : Bool) (v w : Word L) :
    AnalyticAt ℂ (fun t => row l t η θ u a d v w) x := by
  induction l generalizing a v with
  | nil => simp only [row,List.map_nil,List.prod_nil]; exact analyticAt_const
  | cons i l ih =>
    have hcons (y : ℂ) :
        row (i::l) y η θ u = Limit.site i y η (u-θ i) * row l y η θ u := by simp [row]
    simp only [hcons,Matrix.mul_apply,Matrix.sum_apply]
    apply Finset.analyticAt_fun_sum
    intro j _
    apply Finset.analyticAt_fun_sum
    intro k _
    exact (Limit.site_analytic (z := id) (u := fun _ => u-θ i)
      (Limit.s_analytic _ _) (Limit.s_analytic _ _) (Limit.s_analytic _ _) i a j v k).mul (ih j k)

theorem per_z (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (w x u : ℂ) (i j : Sector L M) :
    AnalyticAt ℂ (fun t => per M l t η θ w u i j) x :=
  (row_z l η θ x u false false i.val j.val).add
    (analyticAt_const.mul (row_z l η θ x u true true i.val j.val))

theorem op_z (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (p q x u : ℂ) (i j : Sector L M) :
    AnalyticAt ℂ (fun t => op M l t η θ p q u i j) x := by
  have hprod (a d : Bool) : AnalyticAt ℂ (fun t =>
      (row l t η θ u a d * row l.reverse t η (-θ) u d a) i.val j.val) x := by
    simp only [Matrix.mul_apply]
    apply Finset.analyticAt_fun_sum
    intro k _
    exact (row_z l η θ x u a d i.val k).mul (row_z l.reverse η (-θ) x u d a k j.val)
  have hd (a : Bool) : AnalyticAt ℂ (fun t => diag l t η θ q u a i.val j.val) x :=
    ((Limit.b_analytic x q u).mul (hprod a false)).add
      ((Limit.b_analytic x q (-u)).mul (hprod a true))
  exact ((Limit.b_analytic x p (u+η)).mul (hd false)).add
    ((Limit.b_analytic x p (-u-η)).mul (hd true))

theorem real_sites (hθ : RealSites θ) (r : ℝ) : RealSites ((r:ℂ) • θ) :=
  fun i => by simp [hθ i]

theorem per_adjoint (M : ℕ) (hl : l.Nodup) (hz : conj z = z ∨ conj z = -z)
    (hθ : RealSites θ) (a φ : ℝ) (u : ℂ) :
    (per M l z (I*a) θ (twist φ) (conj u - I*a))ᴴ =
      (twist φ)⁻¹ • per M l z (I*a) θ (twist φ) u := by
  have he (r : ℝ) (hr : r ≠ 0) :
      (per M l r (I*a) θ (twist φ) (conj u - I*a))ᴴ =
        (twist φ)⁻¹ • per M l r (I*a) θ (twist φ) u := by
    have hr' := ofReal_ne_zero.mpr hr
    have hη : (r:ℂ) * (I*a) = I * ((r*a:ℝ):ℂ) := by rw [ofReal_mul,mul_left_comm]
    rw [per_scale hr',per_scale hr',conjTranspose_smul,← starRingEnd_apply,
      map_pow,map_inv₀,conj_ofReal,mul_sub,hη,← show conj ((r:ℂ)*u) = (r:ℂ) * conj u by simp,
      periodic hl (real_sites hθ r) M (r*a) φ,smul_comm]
  ext i j
  have h := Limit.continue_adjoint
    (fun t => per_z l (I*a) θ (twist φ) t (conj u - I*a) j i)
    (fun t => (analyticAt_const (v := (twist φ)⁻¹)).mul (per_z l (I*a) θ (twist φ) t u i j))
    (fun r hr => congrArg (fun A => A i j) (he r hr)) z
  rcases hz with h'|h'
  · rw [h'] at h; exact h
  · rw [h'] at h
    simpa only [per,row,Limit.site,Limit.s_even] using! h

theorem op_adjoint (M : ℕ) (l : List (Fin L)) (hz : conj z = z ∨ conj z = -z)
    (hθ : RealSites θ) (he : conj η = -η) (hp : conj p = -p) (hq : conj q = -q)
    (u : ℂ) : (op M l z η θ p q u)ᴴ = op M l z η θ p q (-conj u) := by
  have hr (r : ℝ) (hn : r ≠ 0) :
      (op M l r η θ p q u)ᴴ = op M l r η θ p q (-conj u) := by
    have hr' := ofReal_ne_zero.mpr hn
    have he' : conj ((r:ℂ) * η) = -((r:ℂ) * η) := by simp [he]
    have hp' : conj (p * (r:ℂ)⁻¹) = -(p * (r:ℂ)⁻¹) := by simp [hp]
    have hq' : conj (q * (r:ℂ)⁻¹) = -(q * (r:ℂ)⁻¹) := by simp [hq]
    rw [op_scale hr',op_scale hr',conjTranspose_smul,← starRingEnd_apply,map_pow,
      map_inv₀,conj_ofReal,open_adj l he' (real_sites hθ r) hp' hq']
    simp
  ext i j
  have h := Limit.continue_adjoint (fun t => op_z l η θ p q t u j i)
    (fun t => op_z l η θ p q t (-conj u) i j)
    (fun r hn => congrArg (fun A => A i j) (hr r hn)) z
  rcases hz with h'|h'
  · rw [h'] at h; exact h
  · rw [h'] at h
    simpa only [op,diag,row,Limit.site,Limit.b,Limit.s_even,Limit.c_even] using! h

/-- With all sites present once the sign is exactly (-1)^L. -/
theorem shifted_rows (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : conj z = z ∨ conj z = -z) (hθ : RealSites θ) (a x : ℝ) (b d : Bool) :
    (row l z (I*a) θ (I*x) b d)ᴴ =
      (-1:ℂ)^L • row l.reverse z (I*a) (-θ) (I*x) d b := by
  have hr (r : ℝ) (hn : r ≠ 0) :
      (row l r (I*a) θ (I*x) b d)ᴴ =
        (-1:ℂ)^L • row l.reverse r (I*a) (-θ) (I*x) d b := by
    have hr' := ofReal_ne_zero.mpr hn
    have hη : (r:ℂ) * (I*a) = I * ((r*a:ℝ):ℂ) := by rw [ofReal_mul,mul_left_comm]
    have hx : (r:ℂ) * (I*x) = I * ((r*x:ℝ):ℂ) := by rw [ofReal_mul,mul_left_comm]
    rw [row_scale hr',row_scale hr',Matrix.smul_apply,Matrix.smul_apply,conjTranspose_smul,
      ← starRingEnd_apply,map_pow,map_inv₀,conj_ofReal,hη,hx,
      open_rows_imaginary l (real_sites hθ r),Open.back,List.length_reverse,smul_neg,
      Limit.length_sites hl hall,smul_comm]
  ext i j
  have h := Limit.continue_adjoint
    (fun t => row_z l (I*a) θ t (I*x) b d j i)
    (fun t => (analyticAt_const (v := (-1:ℂ)^L)).mul
      (row_z l.reverse (I*a) (-θ) t (I*x) d b i j))
    (fun r hn => congrArg (fun A => A i j) (hr r hn)) z
  rcases hz with h'|h'
  · rw [h'] at h; exact h
  · rw [h'] at h
    simpa only [row,Limit.site,Limit.s_even] using! h

theorem op_imaginary (M : ℕ) (l : List (Fin L)) (hz : conj z = z ∨ conj z = -z)
    (hθ : RealSites θ) (a g h x : ℝ) :
    (op M l z (I*a) θ (Limit.ratio z a g) (Limit.ratio z a h) (I*x)).IsHermitian := by
  change _ᴴ = _
  rw [op_adjoint M l hz hθ (by simp) (Limit.ratio_conj hz a g) (Limit.ratio_conj hz a h)]
  simp

#print axioms shifted_rows
#print axioms op_imaginary

/-- Direct consequences for the shifted physical transfer families.
The eigenvectors are not asserted to be regular Bethe vectors here. -/
theorem periodic_basis (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : conj z = z ∨ conj z = -z) (hθ : RealSites θ) (a φ : ℝ) :
    ∃ (B : OrthonormalBasis (Sector L M) ℂ (EuclideanSpace ℂ (Sector L M)))
      (τ : Sector L M → ℂ → ℂ), ∀ u i,
      per M l z (I*a) θ (twist φ) u *ᵥ (B i).ofLp = τ i u • (B i).ofLp := by
  apply Open.joint_adjoint_basis
  · intro u v
    refine Limit.continue_commute (T := fun t => per M l t (I*a) θ (twist φ))
      (per_z l (I*a) θ (twist φ)) ?_ z u v
    intro t ht x y
    rw [per_scale ht,per_scale ht]
    exact ((periodic_commute M hl hall _ _ _ _ _).smul_left _).smul_right _
  intro u
  refine ⟨conj u - I*a,(twist φ)⁻¹,?_⟩
  simpa using per_adjoint M hl hz hθ a φ (conj u - I*a)

theorem open_basis (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : conj z = z ∨ conj z = -z) (hθ : RealSites θ) (a g h : ℝ) :
    ∃ (B : OrthonormalBasis (Sector L M) ℂ (EuclideanSpace ℂ (Sector L M)))
      (τ : Sector L M → ℂ → ℂ), ∀ u i,
      op M l z (I*a) θ (Limit.ratio z a g) (Limit.ratio z a h) u *ᵥ (B i).ofLp =
        τ i u • (B i).ofLp := by
  apply Open.joint_adjoint_basis
  · intro u v
    refine Limit.continue_commute
      (T := fun t => op M l t (I*a) θ (Limit.ratio z a g) (Limit.ratio z a h))
      (op_z l (I*a) θ _ _) ?_ z u v
    intro t ht x y
    rw [op_scale ht,op_scale ht]
    exact ((Open.transfer_commute M hl hall _ _ _ _ _ _).smul_left _).smul_right _
  intro u
  refine ⟨-conj u,1,?_⟩
  rw [one_smul]
  exact op_adjoint M l hz hθ (by simp) (Limit.ratio_conj hz a g) (Limit.ratio_conj hz a h) _

#print axioms periodic_basis
#print axioms open_basis

#print axioms zero_shift
#print axioms per_scale
#print axioms op_scale
#print axioms per_adjoint
#print axioms op_adjoint

end XXZ.Annals55.SiteAdjoint.Scale

