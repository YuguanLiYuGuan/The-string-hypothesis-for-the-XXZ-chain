import XXZ.PhaseFourSiteStripCyclic
import XXZ.PhaseFourSiteStripConnected

/-! Step 69 §4. Lift the two local matrices and the auxiliary
exchange to the common space of one physical spin and two auxiliary
spaces. The physical spin is the outermost index. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step61.Site.Fusion.Spin.MetricForm
open Exchange
variable {M N : ℕ}

abbrev DoubleIndex (M N : ℕ) := Fin (M+1) × Fin (N+1)
abbrev Wide (M N : ℕ) := Bool × DoubleIndex M N
abbrev WideMatrix (M N : ℕ) := Matrix (Wide M N) (Wide M N) ℂ

def auxA (N : ℕ) (G : EndSpace M) : PairMatrix M N :=
  Matrix.of fun q r => if q.2=r.2 then G q.1 r.1 else 0

def auxB (M : ℕ) (G : EndSpace N) : PairMatrix M N :=
  Matrix.of fun q r => if q.1=r.1 then G q.2 r.2 else 0

def liftA (N : ℕ) (A : Local M) : WideMatrix M N :=
  Matrix.of fun q r => if q.2.2=r.2.2 then A (q.2.1,q.1) (r.2.1,r.1) else 0

def liftB (M : ℕ) (B : Local N) : WideMatrix M N :=
  Matrix.of fun q r => if q.2.1=r.2.1 then B (q.2.2,q.1) (r.2.2,r.1) else 0

def liftR (R : PairMatrix M N) : WideMatrix M N :=
  Matrix.of fun q r => if q.1=r.1 then R q.2 r.2 else 0

theorem liftA_apply (A : Local M) (F : Wide M N → ℂ) (q : Wide M N) :
    (liftA N A *ᵥ F) q =
      ∑ b : Bool, ∑ i : Fin (M+1), A (q.2.1,q.1) (i,b) * F (b,i,q.2.2) := by
  simp [Matrix.mulVec,dotProduct,liftA,Fintype.sum_prod_type]

theorem liftB_apply (B : Local N) (F : Wide M N → ℂ) (q : Wide M N) :
    (liftB M B *ᵥ F) q =
      ∑ b : Bool, ∑ j : Fin (N+1), B (q.2.2,q.1) (j,b) * F (b,q.2.1,j) := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp [liftB]

theorem liftR_apply (R : PairMatrix M N) (F : Wide M N → ℂ) (q : Wide M N) :
    (liftR R *ᵥ F) q = (R *ᵥ fun p => F (q.1,p)) q.2 := by
  simp only [Matrix.mulVec,dotProduct]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp [liftR]

theorem liftA_mul (N : ℕ) (A B : Local M) : liftA N A * liftA N B = liftA N (A * B) := by
  ext q r
  change (liftA N A *ᵥ fun s => liftA N B s r) q = _
  rw [liftA_apply]
  simp only [liftA,Matrix.of_apply]
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  by_cases e : q.2.2=r.2.2 <;> simp [e]

theorem liftB_mul (M : ℕ) (A B : Local N) : liftB M A * liftB M B = liftB M (A * B) := by
  ext q r
  change (liftB M A *ᵥ fun s => liftB M B s r) q = _
  rw [liftB_apply]
  simp only [liftB,Matrix.of_apply]
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  by_cases e : q.2.1=r.2.1 <;> simp [e]

theorem liftR_mul (A B : PairMatrix M N) : liftR A * liftR B = liftR (A*B) := by
  ext q r
  change (liftR A *ᵥ fun s => liftR B s r) q = _
  rw [liftR_apply]
  by_cases e : q.1=r.1 <;> simp [liftR,Matrix.mulVec,dotProduct,Matrix.mul_apply,e]

theorem liftR_one (M N : ℕ) : liftR (1:PairMatrix M N) = 1 := by
  ext q r
  simp [liftR,Matrix.one_apply,Prod.ext_iff,ite_and]

theorem liftA_scalar (M N : ℕ) (c : ℂ) :
    liftA N (c • (1:Local M)) = c • (1:WideMatrix M N) := by
  ext q r
  simp only [liftA,Matrix.of_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,Prod.ext_iff]
  split_ifs <;> grind

theorem liftB_scalar (M N : ℕ) (c : ℂ) :
    liftB M (c • (1:Local N)) = c • (1:WideMatrix M N) := by
  ext q r
  simp only [liftB,Matrix.of_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,Prod.ext_iff]
  split_ifs <;> grind

theorem liftA_spin (N : ℕ) (G : EndSpace M) : liftA N (spinLift G) = liftR (auxA N G) := by
  ext q r
  simp only [liftA,spinLift,liftR,auxA,Matrix.of_apply]
  split_ifs <;> rfl

theorem liftB_spin (M : ℕ) (G : EndSpace N) : liftB M (spinLift G) = liftR (auxB M G) := by
  ext q r
  simp only [liftB,spinLift,liftR,auxB,Matrix.of_apply]
  split_ifs <;> rfl

theorem liftA_auxB (A : Local M) (G : EndSpace N) :
    liftA N A * liftR (auxB M G) = liftR (auxB M G) * liftA N A := by
  ext q r
  change (liftA N A *ᵥ fun s => liftR (auxB M G) s r) q =
    (liftR (auxB M G) *ᵥ fun s => liftA N A s r) q
  rw [liftA_apply,liftR_apply]
  simp [liftR,liftA,auxB,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,mul_comm]

theorem liftB_auxA (B : Local N) (G : EndSpace M) :
    liftB M B * liftR (auxA N G) = liftR (auxA N G) * liftB M B := by
  ext q r
  change (liftB M B *ᵥ fun s => liftR (auxA N G) s r) q =
    (liftR (auxA N G) *ᵥ fun s => liftB M B s r) q
  rw [liftB_apply,liftR_apply]
  simp [liftR,liftB,auxA,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,mul_comm]

theorem lift_exchange {η v w : ℂ} (M N : ℕ) (hs : sinh η ≠ 0) (hi : η.re=0) (hw : w.re≠0) :
    liftR (matrix M N η (v-w)) * liftA N (L M η v) * liftB M (L N η w) =
      liftB M (L N η w) * liftA N (L M η v) * liftR (matrix M N η (v-w)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro F
  let G : Triple M N := fun b q => F (b,q)
  have hA (F : Wide M N → ℂ) (q : Wide M N) :
      (liftA N (L M η v) *ᵥ F) q = onA η v (fun b q => F (b,q)) q.1 q.2 :=
    liftA_apply _ _ _
  have hB (F : Wide M N → ℂ) (q : Wide M N) :
      (liftB M (L N η w) *ᵥ F) q = onB η w (fun b q => F (b,q)) q.1 q.2 :=
    liftB_apply _ _ _
  have hR (F : Wide M N → ℂ) (q : Wide M N) :
      (liftR (matrix M N η (v-w)) *ᵥ F) q = onAB η (v-w) (fun b q => F (b,q)) q.1 q.2 := by
    rw [liftR_apply,matrix,LinearMap.toMatrix'_mulVec]
    rfl
  funext q
  simp only [←mulVec_mulVec,hA,hB,hR]
  exact congrFun (congrFun (exchange_identity hs hi hw v G) q.1) q.2

end XXZ.Step61.Site.Fusion.Spin.MetricForm
end

/-! Step 69 §4 (10). Move the auxiliary exchange through one
physical site, then use cyclicity of the trace. -/
noncomputable section
open Complex Matrix Finset
open scoped ComplexConjugate
namespace XXZ.Step61.Site.Fusion.Spin.MetricForm
open Exchange
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M N : ℕ}

theorem reflected_exchange {A B C R : Matrix ι ι ℂ} {b : ℂ}
    (h : R*A*B=B*A*R) (hg : C*B=b • (1:Matrix ι ι ℂ)) (hb : b ≠ 0) :
    C * R * A = A * R * C := by
  have hi : (b⁻¹ • C) * B = 1 := by
    rw [smul_mul_assoc,hg,smul_smul,inv_mul_cancel₀ hb,one_smul]
  have he : C * R * A * B = A * R * C * B := by
    calc
      C * R * A * B = C * (R * A * B) := by simp only [Matrix.mul_assoc]
      _ = C * (B * A * R) := by rw [h]
      _ = A * R * C * B := by
        rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hg,smul_mul_assoc,Matrix.one_mul,smul_mul_assoc,
          Matrix.mul_assoc (A*R),hg,mul_smul_comm,Matrix.mul_one]
  have hd := congrArg (· * (b⁻¹ • C)) he
  simpa only [Matrix.mul_assoc,mul_eq_one_comm.mp hi,Matrix.mul_one] using hd

theorem inverse_exchange {A B R S : Matrix ι ι ℂ} (h : R*A*B=B*A*R) (hi : S*R=1) :
    S * B * A = A * B * S := by
  calc
    S * B * A = S * (B * A * R) * S := by
      simp only [Matrix.mul_assoc,mul_eq_one_comm.mp hi,Matrix.mul_one]
    _ = S * (R * A * B) * S := by rw [h]
    _ = A * B * S := by rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hi,Matrix.one_mul]

theorem cancel_trace {A B C D R S X Y : Matrix ι ι ℂ} {a b : ℂ}
    (h : R*A*B=B*A*R) (hi : S*R=1) (hg : C*B=b • (1:Matrix ι ι ℂ))
    (hd : D*A=a • (1:Matrix ι ι ℂ)) (hb : b ≠ 0) (hx : A*X=X*A) (hy : C*Y=Y*C) :
    (B*X*C * R * (A*Y*D) * S).trace = (a*b) * (X*R*Y*S).trace := by
  have he := reflected_exchange h hg hb
  have hh := inverse_exchange h hi
  have hk : X * C * R * A * Y = A * (X * R * Y * C) := by
    calc
      X * C * R * A * Y = X * (C * R * A) * Y := by simp only [Matrix.mul_assoc]
      _ = X * (A * R * C) * Y := by rw [he]
      _ = A * (X * R * Y * C) := by
        rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←hx,Matrix.mul_assoc _ C Y,hy]
        simp only [Matrix.mul_assoc]
  calc
    (B*X*C * R * (A*Y*D) * S).trace =
        (B * (X*C*R*A*Y) * D * S).trace := by simp only [Matrix.mul_assoc]
    _ = (B*A * (X*R*Y*C*D*S)).trace := by rw [hk];simp only [Matrix.mul_assoc]
    _ = (X*R*Y*C*D*(S*B*A)).trace := by
      rw [trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = (X*R*Y*C*(D*A)*B*S).trace := by rw [hh];simp only [Matrix.mul_assoc]
    _ = (a*b) * (X*R*Y*S).trace := by
      rw [hd,mul_smul_comm,Matrix.mul_one,smul_mul_assoc,Matrix.mul_assoc _ C B,hg,
        mul_smul_comm,Matrix.mul_one,smul_smul,smul_mul_assoc,trace_smul,smul_eq_mul]

def part (U : WideMatrix M N) (a b : Bool) : PairMatrix M N :=
  Matrix.of fun q r => U (a,q) (b,r)

theorem part_mul (U V : WideMatrix M N) (a b : Bool) :
    part (U*V) a b = ∑ c : Bool, part U a c * part V c b := by
  ext q r
  simp only [part,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply]
  rw [Fintype.sum_prod_type]

theorem part_mul_right (U : WideMatrix M N) (R : PairMatrix M N) (a b : Bool) :
    part (U * liftR R) a b = part U a b * R := by
  rw [part_mul]
  have he (c : Bool) : part (liftR R) c b = if c=b then R else 0 := by
    ext q r
    by_cases h : c=b <;> simp [part,liftR,h]
  simp [he]

theorem trace_parts (U : WideMatrix M N) :
    U.trace = ∑ a : Bool, (part U a a).trace := by
  simp only [Matrix.trace,Matrix.diag,part,Matrix.of_apply]
  rw [Fintype.sum_prod_type]

theorem trace_liftR (R : PairMatrix M N) : (liftR R).trace = 2*R.trace := by
  rw [trace_parts]
  have h (b : Bool) : part (liftR R) b b = R := by ext; simp [part,liftR]
  simp [h,two_mul]

def pairing (R : PairMatrix M M) (X Y : EndSpace M) :=
  (auxB M X * R * auxA M Y * R⁻¹).trace

theorem physical_sum (R : PairMatrix M M) (U V : Local M) :
    (liftB M U * liftR R * (liftA M V * liftR R⁻¹)).trace =
      ∑ i : Label, pairing R
        (Matrix.of fun k l => U (k,i.2) (l,i.1)) (Matrix.of fun k l => V (k,i.1) (l,i.2)) := by
  rw [trace_parts,Fintype.sum_prod_type,Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [part_mul,trace_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [part_mul_right,part_mul_right,pairing,Matrix.mul_assoc (auxB _ _ * _) _ _]
  rfl

end XXZ.Step61.Site.Fusion.Spin.MetricForm
end

