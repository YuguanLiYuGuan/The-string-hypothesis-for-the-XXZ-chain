import XXZ.PhaseFourSiteStripOpposite
import XXZ.PhaseFourSiteLightHS

/-! Step 69 §6 (15). Expand the homogeneous double row as
a finite sum of products of forward and backward passes, and then
restrict to the half-filled sector. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step61.Site.Fusion.Spin.Pass
open Exchange Bethe Step37 Step33
variable {M n : ℕ}

def boundary (η v : ℂ) (k l : Fin (M+1)) :=
  sinh (2*v+M*η) / (2*cosh v*cshift η v M) *
    (leftD (cshift η v) M l.val * rightD (cshift η v) M k.val)

def chain (n M : ℕ) (η v : ℂ) : Matrix (Bits n) (Bits n) ℂ :=
  ∑ k : Fin (M+1), ∑ l : Fin (M+1),
    boundary η v k l • (row M η v Fin.revPerm k l * row M η v 1 l k)

theorem pass_sum (M : ℕ) (η v : ℂ) (p : Equiv.Perm (Fin n)) (i : Fin (M+1))
    (f : Aux (Fin n)) (x : Bits n) :
    pass M η (fun _ => v) (List.ofFn p).reverse f i.val x =
      ∑ j : Fin (M+1), ∑ y : Bits n, row M η v p i j x y * f j.val y := by
  rw [←ordered_apply M η (fun _ : Fin n => v) (List.ofFn p).reverse f (i,x),
    Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  rfl

theorem ket_entry (M : ℕ) (η v : ℂ) (k l : Fin (M+1)) (s : Word n) (x : Bits (2*n)) :
    pass M η (fun _ => v) (order (2*n)).reverse (ket k.val s) l.val x =
      row M η v 1 l k x (sectorBits s) := by
  have e : order (2*n) = List.ofFn (1 : Equiv.Perm (Fin (2*n))) := rfl
  rw [e,pass_sum]
  simp [ket,basisAmplitude,←Fin.ext_iff]

theorem chain_entry (M : ℕ) (η v : ℂ) (s t : Word n) :
    chain (2*n) M η v (sectorBits s) (sectorBits t) = Step61.Site.Fusion.transfer n M η v s t := by
  have e (f : Aux (Fin (2*n))) (k : Fin (M+1)) :
      pass M η (fun _ => v) (order (2*n)) f k.val (sectorBits s) =
      ∑ l : Fin (M+1), ∑ x : Bits (2*n),
        row M η v Fin.revPerm k l (sectorBits s) x * f l.val x := by
    simpa only [reversed,order] using pass_sum M η v Fin.revPerm k f (sectorBits s)
  simp only [chain,Step61.Site.Fusion.transfer,auxTrace,Pi.zero_apply,sub_zero,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,e,middle,add_zero,ket_entry,Finset.mul_sum,Matrix.mul_apply,boundary]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

end XXZ.Step61.Site.Fusion.Spin.Pass
end

/-! Step 69 §6. The product of two restricted matrices is the
restriction of the product because the double row preserves the
number of down spins. -/
noncomputable section
open Complex Matrix Finset Function
namespace XXZ.Step61.Site.Fusion.Spin.Pass
open Bethe Exchange Step33 Step37
variable {M n : ℕ}

theorem down_update (x : Bits n) (i : Fin n) (b : Bool) :
    numberDown (update x i b) + (x i).toNat = numberDown x + b.toNat := by
  have he : (∑ j ∈ univ.erase i, if update x i b j then 1 else 0) =
      ∑ j ∈ univ.erase i, if x j then 1 else 0 := by
    refine sum_congr rfl fun j hj => ?_
    rw [update_of_ne (mem_erase.mp hj).1]
  rw [numberDown,numberDown,←sum_erase_add _ _ (mem_univ i),
    ←sum_erase_add univ (fun j => if x j then 1 else 0) (mem_univ i),he,update_self]
  cases b <;> cases x i <;> simp

theorem pass_count (η v : ℂ) (a : List (Fin n)) (f : Aux (Fin n)) (m : ℕ)
    (hf : ∀ k ≤ M, ∀ x, k + numberDown x ≠ m → f k x=0) :
    ∀ k ≤ M, ∀ x, k + numberDown x ≠ m → pass M η (fun _ => v) a f k x=0 := by
  induction a with
  | nil => exact hf
  | cons i a ih =>
    intro k hk x hx
    rw [pass,gate,ih k hk x hx,mul_zero,mul_zero]
    cases he : x i
    · have h := down_update x i true
      simp [he] at h
      by_cases g : 0<k
      · simp [g,ih (k-1) (by omega) (update x i true) (by omega)]
      simp [g]
    have h := down_update x i false
    simp [he] at h
    by_cases g : k<M
    · simp [g,ih (k+1) (by omega) (update x i false) (by omega)]
    simp [g]

theorem row_count (η v : ℂ) (p : Equiv.Perm (Fin n)) (k l : Fin (M+1))
    (x y : Bits n) (h : k.val + numberDown x ≠ l.val + numberDown y) :
    row M η v p k l x y = 0 := by
  let f : Aux (Fin n) := fun m z => if m=l.val then if z=y then 1 else 0 else 0
  have he := pass_count (M:=M) η v (List.ofFn p).reverse f (l.val + numberDown y)
    (fun m _ z hz => by
      dsimp only [f];split_ifs with hh hj
      · exact (hz (by rw [hh,hj])).elim
      all_goals rfl)
    k.val (by omega) x h
  rw [pass_sum M η v p k] at he
  simpa [f,←Fin.ext_iff] using he

theorem chain_count (M : ℕ) (η v : ℂ) (x y : Bits n) (h : numberDown x ≠ numberDown y) :
    chain n M η v x y = 0 := by
  simp only [chain,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
  refine mul_eq_zero_of_right _ (sum_eq_zero fun z _ => ?_)
  by_cases e : k.val + numberDown x = l.val + numberDown z
  · rw [row_count η v 1 l k z y (by omega),mul_zero]
  rw [row_count η v Fin.revPerm k l x z e,zero_mul]

theorem chain_pair (M N : ℕ) (η v w : ℂ) (s t : Word n) :
    (chain (2*n) M η v * chain (2*n) N η w) (sectorBits s) (sectorBits t) =
      (Step61.Site.Fusion.transfer n M η v * Step61.Site.Fusion.transfer n N η w) s t := by
  have hn : numberDown (sectorBits t) = n := by simp [numberDown,sectorBits,t.property]
  have he := expand_fixed (M:=n) (fun x => chain (2*n) N η w x (sectorBits t))
    (fun x h => chain_count N η w _ _ (by rwa [hn]))
  change (chain (2*n) M η v *ᵥ (fun x => chain (2*n) N η w x (sectorBits t))) (sectorBits s) = _
  rw [he,Matrix.mulVec_sum,Finset.sum_apply,Matrix.mul_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,chain_entry]
  simp [Matrix.mulVec,dotProduct,basisAmplitude,chain_entry,mul_comm]

end XXZ.Step61.Site.Fusion.Spin.Pass
end

/-! Step 69 §6 (15)–(17). The two middle passes are expressed
using the inverse of the partial transpose before regrouping the
matrix elements in the order in which they act. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step61.Site.Fusion.Spin.Pass
open Exchange MetricForm
variable {M N : ℕ} {η v w : ℂ}

theorem regroup (n : ℕ) (hs : sinh η ≠ 0) (hi : η.re=0) (hw : w.re≠0)
    (hx : (v-reflected N η w).re ≠ 0) (i j : Fin (M+1)) (k l : Fin (N+1)) :
    (row M η v Fin.revPerm i j * row M η v 1 j i) *
      (row N η w Fin.revPerm k l * row N η w 1 l k) =
      ∑ q : DoubleIndex M N, ∑ p : DoubleIndex M N,
        coefficient (crossed M N η v w) j l (i,k) q p •
          ((row M η v Fin.revPerm i j * row N η w Fin.revPerm q.2 p.2) *
           (row M η v 1 p.1 q.1 * row N η w 1 l k) : Matrix (Bits n) (Bits n) ℂ) := by
  rw [Matrix.mul_assoc,←Matrix.mul_assoc (row M η v 1 j i),
    resolve n hs hi hw hx j l (i,k)]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Matrix.mul_assoc]

theorem chain_regroup (n : ℕ) (hs : sinh η ≠ 0) (hi : η.re=0) (hw : w.re≠0)
    (hx : (v-reflected N η w).re ≠ 0) :
    chain n M η v * chain n N η w =
      ∑ i : Fin (M+1), ∑ j : Fin (M+1), ∑ k : Fin (N+1), ∑ l : Fin (N+1),
        ∑ q : DoubleIndex M N, ∑ p : DoubleIndex M N,
          (boundary η v i j * boundary η w k l *
            coefficient (crossed M N η v w) j l (i,k) q p) •
              ((row M η v Fin.revPerm i j * row N η w Fin.revPerm q.2 p.2) *
               (row M η v 1 p.1 q.1 * row N η w 1 l k)) := by
  rw [chain,chain]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    regroup n hs hi hw hx,Finset.smul_sum,smul_smul,mul_assoc]
  simp only [mul_left_comm]

end XXZ.Step61.Site.Fusion.Spin.Pass
end

/-! Step 69 §6 (18), the average before dividing by the number
of half-filled words. The finite coefficient sum is independent
of the chain length. -/
noncomputable section
open Matrix Complex Finset
namespace XXZ.Step61.Site.Fusion.Spin.Pass
open Exchange MetricForm Step33 Step37 Bethe
variable {M N n : ℕ} {η v : ℂ} {K : ℝ}

def restrict (n : ℕ) (A : Matrix (Bits (2*n)) (Bits (2*n)) ℂ) : FcMat n :=
  A.submatrix sectorBits sectorBits

theorem sector_embedding (n : ℕ) : Function.Injective (sectorBits (L:=2*n) (M:=n)) := by
  intro i j e
  apply Subtype.ext
  ext k
  simpa [sectorBits] using congrFun e k

def total (U : FcMat n) (A : Matrix (Bits (2*n)) (Bits (2*n)) ℂ) :=
  ∑ r, ‖(Uᴴ * restrict n A * U) r r‖

theorem total_scalar (U : FcMat n) (A : Matrix (Bits (2*n)) (Bits (2*n)) ℂ)
    (c : ℂ) : total U (c • A) = ‖c‖ * total U A := by
  rw [total,total]
  have h : restrict n (c • A) = c • restrict n A := rfl
  rw [h,mul_smul_comm,smul_mul_assoc]
  simp [Finset.mul_sum]

theorem total_sum {ι : Type} [Fintype ι] (U : FcMat n)
    (A : ι → Matrix (Bits (2*n)) (Bits (2*n)) ℂ) (b : ι → ℝ)
    (h : ∀ i, total U (A i) ≤ b i*K) :
    total U (∑ i, A i) ≤ (∑ i, b i)*K := by
  have he : restrict n (∑ i, A i) = ∑ i, restrict n (A i) := by
    ext p q
    simp [restrict,Matrix.sum_apply]
  rw [Finset.sum_mul]
  refine le_trans ?_ (sum_le_sum fun i _ => h i)
  simp only [total,he,Finset.mul_sum,Finset.sum_mul,Matrix.sum_apply]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_le_sum fun _ _ => norm_sum_le _ _

def weightsSum (M N : ℕ) (η v w : ℂ) :=
  ∑ i : Fin (M+1), ∑ j : Fin (M+1), ∑ k : Fin (N+1), ∑ l : Fin (N+1),
    ∑ q : DoubleIndex M N, ∑ p : DoubleIndex M N,
      ‖boundary η v i j * boundary η w k l * coefficient (crossed M N η v w) j l (i,k) q p‖

theorem total_product {U : FcMat n} (ho : U * Uᴴ = 1)
    (hs : sinh η ≠ 0) (hi : η.re=0) (hv : v.re≠0)
    (hb : ∀ (p : Equiv.Perm (Fin (2*n))) (i j : Fin (M+1)) (k l : Fin (M+3)),
      square (row M η (v+η) p i j * row (M+2) η v p k l) ≤ K) :
    (∑ r, ‖(Uᴴ * (Step61.Site.Fusion.transfer n M η (v+η) * Step61.Site.Fusion.transfer n (M+2) η v) * U) r r‖) ≤
      weightsSum M (M+2) η (v+η) v * K := by
  have hx : (v+η - reflected (M+2) η v).re ≠ 0 := by
    simp [reflected,hi]
    exact fun e => hv (by linarith)
  have he : restrict n (chain (2*n) M η (v+η) * chain (2*n) (M+2) η v) =
      Step61.Site.Fusion.transfer n M η (v+η) * Step61.Site.Fusion.transfer n (M+2) η v := by
    ext i j
    exact chain_pair _ _ _ _ _ i j
  rw [←he]
  change total U _ ≤ _
  rw [chain_regroup _ hs hi hv hx,weightsSum]
  refine total_sum U _ _ fun i => total_sum U _ _ fun j =>
    total_sum U _ _ fun k => total_sum U _ _ fun l =>
    total_sum U _ _ fun q => total_sum U _ _ fun p => ?_
  rw [total_scalar]
  exact mul_le_mul_of_nonneg_left
    (physical_trace ho (sector_embedding n) (hb Fin.revPerm i j q.2 p.2) (hb 1 p.1 q.1 l k)) (norm_nonneg _)

end XXZ.Step61.Site.Fusion.Spin.Pass
end

/-! Step 69 §6. Evaluate the same product on the actual
orthogonal frame of the homogeneous chain. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step61.Site.Fusion.Spin.Pass
open Step33 Step37 Step65.Ray Step65.Station Step70.Fusion
variable {M N n : ℕ} {a : ℝ} {η u v : ℂ} {K : ℝ}

theorem orthogonal (d : Step65.Physical.Data n a) :
    (along d.H (atAngle a))ᴴ = (along d.H (atAngle a))ᵀ := by
  rw [along,parameter,d.frame.at_center]
  ext i j
  simp [Step60.Free.toComplex]

theorem diagonal_probe (d : Step65.Physical.Data n a) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : Irrational a) (hv : v.re ≠ 0) (i : Word n) :
    ((along d.H (atAngle a))ᴴ *
      (Step61.Site.Fusion.transfer n M (atAngle a) u * Step61.Site.Fusion.transfer n N (atAngle a) v) * along d.H (atAngle a)) i i =
      probe d i M u * probe d i N v := by
  rw [orthogonal,Matrix.mul_assoc]
  change column d.H i (atAngle a) ⬝ᵥ ((Step61.Site.Fusion.transfer n M (atAngle a) u * Step61.Site.Fusion.transfer n N (atAngle a) v)
    *ᵥ column d.H i (atAngle a)) = _
  rw [←mulVec_mulVec,actual_transfer d ha hi i hv,←probe_eval d ha hi i N hv,mulVec_smul,
    dotProduct_smul,smul_eq_mul,mul_comm]
  rfl

theorem probe_bound (d : Step65.Physical.Data n a) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : Irrational a) (hv : v.re≠0)
    (hb : ∀ (p : Equiv.Perm (Fin (2*n))) (i j : Fin (M+1)) (k l : Fin (M+3)),
      square (row M (atAngle a) (v+atAngle a) p i j * row (M+2) (atAngle a) v p k l) ≤ K) :
    (∑ r, ‖probe d r M (v+atAngle a) * probe d r (M+2) v‖) ≤
      weightsSum M (M+2) (atAngle a) (v+atAngle a) v * K := by
  have ho : along d.H (atAngle a) * (along d.H (atAngle a))ᴴ = 1 := by
    rw [orthogonal]
    exact mul_eq_one_comm.mp (Step65.Station.physical d.frame (parameter a).symm)
  have hz := Step65.Ray.pure a
  have he := total_product ho (pivots n ha hi).sinh_ne hz hv hb
  simp only [diagonal_probe d ha hi hv] at he
  exact he

end XXZ.Step61.Site.Fusion.Spin.Pass
end


