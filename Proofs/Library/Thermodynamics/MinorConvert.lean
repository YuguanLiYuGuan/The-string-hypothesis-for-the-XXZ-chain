import XXZ.PhaseFourMinorBridge
import XXZ.PhaseFourMinorSolve

/-! Converting the triangular calculation back to the original selected
matrix. The two index sets need not be definitionally equal. -/
noncomputable section
open Real Matrix
namespace XXZ.Step70.Volume
variable {m N H : Type} [Fintype m] [DecidableEq m] [Fintype N] [DecidableEq N]
    [Fintype H] [DecidableEq H]
    {J : Matrix N N ℂ} {U : Matrix N m ℂ} {V : Matrix m N ℂ}
    {S G F : Matrix H H ℂ} {n b : ℕ} {w : m → ℝ} {B C P q K a : ℝ} {r : ℕ}

/-- X and Y act on the rows and columns of the selected block, respectively. -/
structure Change (X Y' : Matrix H m ℂ) (Y X' : Matrix m H ℂ) (a : ℝ) : Prop where
  src : Y'*Y=1
  dest : X*X'=1
  rev : X'*X=1
  source : Entry Y a
  target : Entry X a
  sourceBack : Entry Y' a
  targetBack : Entry X' a

variable {X Y' : Matrix H m ℂ} {Y X' : Matrix m H ℂ}

theorem Change.back (h : Change X Y' Y X' a) {A : Matrix m m ℂ}
    {W : Matrix H (Fin r) ℂ} {Z : Matrix (Fin r) H ℂ} {R : Matrix H H ℂ}
    (he : (X*A*Y-W*Z)*R=1) :
    (A-X'*W*(Z*Y'))*(Y*R*X)=1 := by
  have hh : (A-X'*W*(Z*Y'))*Y=X'*(X*A*Y-W*Z) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,←Matrix.mul_assoc X' (X*A),←Matrix.mul_assoc X' X,h.rev,
      Matrix.one_mul,Matrix.mul_assoc (X'*W),Matrix.mul_assoc Z,h.src,Matrix.mul_one,
      Matrix.mul_assoc]
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hh,Matrix.mul_assoc X' _ R,he,
    Matrix.mul_one,h.rev]

theorem Coordinates.convert (h : Coordinates n b C B w J U V) (hc : Change X Y' Y X' a)
    (h₀ : F*S=1) (hp : Entry F (poly P n))
    (he : Entry (S+G-X*(V*J*U)*Y) (1/(16*(n:ℝ)^2*poly P n)))
    (hs : ∀ k, Series.Decomp G (r*k) 1 q (K*(1/2)^k))
    (hn : 0 < (n:ℝ)) (ha : 0 ≤ P) (hC : 1 ≤ B) (h₁ : 1 ≤ log n)
    (hlog : (r:ℝ)*((P+3) / log 2 + 1) ≤ log n)
    (hk : 16*K ≤ n) (hK : 0 ≤ K) (hdim : Fintype.card H = Fintype.card m)
    (hw : Fintype.card H*(a*1) ≤ poly B n)
    (hq : Fintype.card H*(q*a) ≤ poly B n)
    (hl : Fintype.card H*((Fintype.card H * (a*(2*poly P n)))*a) ≤ poly B n)
    (hsize : B*(log n)^2 ≤ (Fintype.card m:ℝ)) : Conditions n b C B w J U V := by
  have hd := h.size.trans h.dim
  have hm : (Fintype.card H:ℝ) ≤ 2*n := by exact_mod_cast (show Fintype.card H ≤ 2*n by omega)
  obtain ⟨s,W,Z,R,hr,hR,hW,hZ,hF⟩ := truncate hn (exp_pos (P*log n)) le_rfl ha hm
    h₀ hp he le_rfl hC h₁ hlog hk hK hs
  obtain ⟨I,H₁,T,hI,hH,hT,hI',hH',hT'⟩ := h.inverses
  exact ⟨h.dim,h.size,h.weights,h.global_bound,h.local_bound,h.target,h.source,
    I,H₁,T,s,X'*W,Z*Y',Y*R*X,by exact_mod_cast hr.trans hsize,hr,hI,hH,hT,hc.back hR,
    hI',hH',hT',(hc.targetBack.prod hW).weaken hw,(hZ.prod hc.sourceBack).weaken hq,
    ((hc.source.prod hF).prod hc.target).weaken hl⟩

end XXZ.Step70.Volume
end
