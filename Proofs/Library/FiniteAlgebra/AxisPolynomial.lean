import XXZ.PhaseThreeAxisSingleton
import XXZ.PhaseThreePrimitiveSimple
import XXZ.PhaseThreeAnchorActual

/-! Step 31 check T1, exterior D.6. The integral polynomial tests used
for the Step 60 leading coefficient act on every simple sheet of the
actual saturated algebra. We check commutation over the infinitely many
regular rational points, then use joint interpolation. Compare
PhaseThreeRadiusAnchor.on_basis and PhaseThreePrimitiveSimple. -/

noncomputable section
open Polynomial Matrix Set Filter
open scoped Classical Topology Matrix.Norms.Operator
namespace XXZ.Arithmetic.Axis
open Step33 Step37 Step61.Fixed Step61.Fixed.Comparison Exterior

variable {n : ℕ} {a : ℂ}

theorem tests_commute {M N : Sq n ℤ[X]} (hm : M ∈ integralTests n)
    (hn : N ∈ integralTests n) : M * N = N * M := by
  apply Matrix.ext
  intro i j
  apply Polynomial.map_injective (Int.castRingHom ℚ) (by exact Int.cast_injective)
  apply eq_of_infinite_eval_eq
  apply frequently_cofinite_iff_infinite.mp
  apply Filter.Eventually.frequently
  filter_upwards [eventually_regular] with q hq
  change atQ q (M*N) i j = atQ q (N*M) i j
  have ha : atQ q M * atQ q N = atQ q N * atQ q M := by
    obtain ⟨P,hP⟩ := mem_order_eval (hm q hq)
    obtain ⟨Q,hQ⟩ := mem_order_eval (hn q hq)
    rw [←hP,←hQ,←Matrix.map_mul,←Matrix.map_mul,
      order_commute n (coeffCommute_all n) P.property Q.property]
  rw [map_mul,map_mul,ha]

theorem tests_samples {M : Sq n ℤ[X]} (hm : M ∈ integralTests n)
    (sm : ‖Complex.exp (-a)‖ < 1) (i : Fin (2*n+1)) :
    specializeC (Complex.exp (-a)) M * samples n a i =
      samples n a i * specializeC (Complex.exp (-a)) M := by
  rw [samples,value_sum n sm,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_smul,Matrix.smul_mul,normalizedBaxter,Matrix.mul_smul,
    Matrix.smul_mul,←map_mul,←map_mul,tests_commute hm (cleared_test _ _)]

private theorem coord_eq {c : Word n → Coords n}
    {v : Module.Basis (Word n) ℂ (Word n → ℂ)}
    (hv : ∀ i k, samples n a k *ᵥ v i = c i k • v i)
    {w : Word n → ℂ} {u : Coords n}
    (hw : ∀ k, samples n a k *ᵥ w = u k • w)
    (i : Word n) (hi : v.repr w i ≠ 0) : c i = u := by
  funext k
  have ht : ∑ j, v.repr w j • c j k • v j = u k • w := by
    simp_rw [←hv,←mulVec_smul]
    rw [←mulVec_sum,v.sum_repr,hw]
  have h := congrArg (v.coord i) ht
  simp [map_sum,map_smul,Module.Basis.coord_apply,Finsupp.single_apply,smul_eq_mul] at h
  exact mul_right_cancel₀ hi (by rw [mul_comm];exact h)

private theorem joint_span {c : Word n → Coords n} (hi : Function.Injective c)
    {v : Module.Basis (Word n) ℂ (Word n → ℂ)}
    (hv : ∀ i k, samples n a k *ᵥ v i = c i k • v i)
    {w : Word n → ℂ} (i : Word n)
    (hw : ∀ k, samples n a k *ᵥ w = c i k • w) : ∃ l : ℂ, w = l • v i := by
  refine ⟨v.repr w i,?_⟩
  calc
    w = ∑ j, v.repr w j • v j := (v.sum_repr w).symm
    _ = _ := by
      apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      intro j _ hj
      have hz : v.repr w j = 0 := by
        by_contra ne
        exact hj (hi (coord_eq hv hw j ne))
      rw [hz,zero_smul]

def eigen (M : Sq n ℂ) (q : ℂ) (u : Coords n) : ℂ :=
  if h : ∃ l : ℂ, ∃ (y : ℂ) (w : Word n → ℂ), Complex.exp (-y) = q ∧ w ≠ 0 ∧
    (∀ k, samples n y k *ᵥ w = u k • w) ∧ M *ᵥ w = l • w then h.choose else 0

theorem eigen_norm (M : Sq n ℂ) (q : ℂ) (u : Coords n) :
    ‖eigen M q u‖ ≤ ‖M‖ * ‖(1 : Sq n ℂ)‖ := by
  rw [eigen]
  split
  · rename_i h
    obtain ⟨_,w,_,hw,_,he⟩ := h.choose_spec
    exact spectrum.norm_le_norm_mul_of_mem
      ((WallExchange.spectrum_mulVec_iff _ _).mpr ⟨w,hw,he⟩)
  · rw [norm_zero];positivity

theorem Joint.action {c : Word n → Coords n} (h : Joint n a c)
    (sm : ‖Complex.exp (-a)‖ < 1) (M : Sq n ℂ)
    (comm : ∀ i, M * samples n a i = samples n a i * M) :
    M ∈ fcAlgebra n (2*Complex.cosh a) ∧
    ∀ (u : Coords n) (w : Word n → ℂ), w ≠ 0 →
      (∀ i, samples n a i *ᵥ w = u i • w) →
      M *ᵥ w = eigen M (Complex.exp (-a)) u • w := by
  obtain ⟨v,hv⟩ := h.basis sm
  have span (i) : ∃ l : ℂ, M *ᵥ v i = l • v i := by
    apply joint_span h.1 hv i
    intro j
    rw [mulVec_mulVec,←comm,←mulVec_mulVec,hv,mulVec_smul]
  choose l hl using span
  have act (i) (w : Word n → ℂ) (hw : ∀ k, samples n a k *ᵥ w = c i k • w) :
      M *ᵥ w = l i • w := by
    obtain ⟨t,rfl⟩ := joint_span h.1 hv i hw
    rw [mulVec_smul,hl,smul_comm]
  constructor
  · choose p hp using fc_interpolate (fcAlgebra n (2*Complex.cosh a))
      (samples n a) (fun _ => value_mem _ sm _) v c h.1 hv
    have he : M = ∑ i, l i • (p i).val := by
      apply Matrix.ext_iff_mulVec.mpr
      intro w
      rw [←v.sum_repr w,mulVec_sum,mulVec_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mulVec_smul,mulVec_smul,hl,sum_mulVec]
      simp only [smul_mulVec,hp,smul_ite,smul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true]
    rw [he]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (p i).property _
  · intro u w nw hw
    obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp
      ((map_ne_zero_iff v.repr v.repr.injective).mpr nw)
    have hu := coord_eq hv hw i hi
    subst u
    rw [act i w hw,eigen]
    split
    · rename_i e
      obtain ⟨y,z,eq,nz,hz,hM⟩ := e.choose_spec
      have hh (k) : samples n a k *ᵥ z = c i k • z := by
        have sy : ‖Complex.exp (-y)‖ < 1 := by rwa [eq]
        have same : samples n a k = samples n y k := by
          rw [samples,samples,value_sum n sm,value_sum n sy,eq]
        rw [same,hz]
      exact congrArg (· • w) (smul_left_injective ℂ nz ((act i z hh).symm.trans hM))
    · rename_i e
      exact False.elim (e ⟨l i,a,v i,rfl,v.ne_zero i,hv i,hl i⟩)

def frameCoord (p : Frame n) (j : Word n) :=
  encode n (FcWronskian.A n (p.line j).w)

theorem frame_action (p : Frame n) (i : Word n) (k : Fin (2*n+1)) :
    samples n p.η k *ᵥ p.basis i = frameCoord p i k • p.basis i := by
  have hp : 0 < p.η := by rw [←p.eta_eq i];exact (p.line i).pos
  rw [samples,value_real _ hp]
  have h := (p.line i).eigen_A k.val
  rw [p.q_eq,p.v_eq] at h
  exact h

theorem frame_pos (p : Frame n) : 0 < p.η := by
  have ne : Nonempty (Word n) := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (Word n) by rw [sector_card];exact Nat.choose_pos (by omega))
  obtain ⟨i⟩ := ne
  rw [←p.eta_eq i]
  exact (p.line i).pos

theorem frame_joint (p : Frame n) : Joint n p.η (frameCoord p) := by
  have h (i : Word n) : recover n (frameCoord p i) = FcWronskian.A n (p.line i).w := by
    symm
    apply Lagrange.eq_interpolate (index_injective n).injOn
    rw [Finset.card_univ,Fintype.card_fin]
    apply degree_le_natDegree.trans_lt
    exact_mod_cast (FcWronskian.A_leading n (p.line i).w).2.1.le.trans_lt (Nat.lt_succ_self _)
  refine ⟨fun i j e => p.baxter_injective ((h i).symm.trans
    ((congrArg (recover n) e).trans (h j))), fun i => ?_⟩
  exact (sample_iff (norm_exp_small (frame_pos p)) _).mpr
    ⟨p.basis i,p.basis.ne_zero i,frame_action p i⟩

end XXZ.Arithmetic.Axis
end
