import XXZ.PhaseFourSiteStripUniform

/-! Step 69 §§4–5. The semidefinite locus is closed. By (11)
it is also open, so the sign at one point propagates throughout
a connected interval of parameters. -/
noncomputable section
open Matrix Complex Metric Filter
open scoped Matrix.Norms.Operator Topology
namespace XXZ.Step61.Site.Fusion.Spin
variable {M : ℕ} {T : Type} [TopologicalSpace T]
  {η v : T → ℂ} {Q : T → EndSpace M → ℝ}

theorem of_sphere {A : EndSpace M → ℝ}
    (ha : ∀ (c : ℂ) (G : EndSpace M), A (c • G) = ‖c‖^2*A G)
    (hb : ∀ G ∈ sphere (0:EndSpace M) 1, 0 ≤ A G) (G : EndSpace M) : 0 ≤ A G := by
  by_cases h : G=0
  · subst G
    have he : A 0=0 := by simpa using ha 0 0
    exact he.ge
  let b : ℂ := (‖G‖:ℂ)⁻¹
  have he := norm_pos_iff.mpr h
  have hn : ‖b‖ = ‖G‖⁻¹ := by simp [b]
  have hh := hb (b • G) (by rw [mem_sphere,dist_zero_right,norm_smul,hn,inv_mul_cancel₀ he.ne'])
  rw [ha,hn] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity)

theorem Conservation.propagate [PreconnectedSpace T] (h : ∀ t, Conservation (η t) (v t) (Q t))
    (hp : ∀ t, Regular M (η t)) (hi : ∀ t, (η t).re=0) (hv : ∀ t, (v t).re≠0)
    (hc : Continuous (fun p : T × EndSpace M => Q p.1 p.2))
    (hQ : ∀ t (c : ℂ) (G : EndSpace M), Q t (c • G) = ‖c‖^2*Q t G)
    (s : T) (hs : ∀ G, 0 ≤ Q s G) (t : T) : ∀ G, 0 ≤ Q t G := by
  let A := {a : T | ∀ G, 0 ≤ Q a G}
  have h₁ : IsClosed A := by
    rw [show A = ⋂ G, {a : T | 0 ≤ Q a G} by ext; simp [A]]
    exact isClosed_iInter fun G => isClosed_le continuous_const
      (hc.comp (continuous_id.prodMk (continuous_const (y:=G))))
  have h₂ : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    have hg : ∀ᶠ b in 𝓝 a, ∀ G ∈ sphere (0:EndSpace M) 1, 0 < Q b G := by
      refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually ?_
      intro G hG
      have hn : G ≠ 0 := by intro e; simp [e] at hG
      exact (isOpen_lt (continuous_const (y:=(0:ℝ))) hc).eventually_mem
        (show (a,G) ∈ {z : T × EndSpace M | 0 < Q z.1 z.2} from
          (h a).positive (hp a) (hi a) (hv a) ha hn)
    exact hg.mono fun b hb => of_sphere (hQ b) (fun G hG => (hb G hG).le)
  have ha : A = Set.univ := IsClopen.eq_univ ⟨h₁,h₂⟩ ⟨s,hs⟩
  change t ∈ A
  rw [ha]
  exact Set.mem_univ _

theorem L_continuous {X : Type} [TopologicalSpace X] {α β : X → ℂ}
    (ha : Continuous α) (hb : Continuous β) (i j : State M) :
    Continuous (fun x => L M (α x) (β x) i j) := by
  simp only [L,Matrix.of_apply,S,p]
  exact ((continuous_sinh.comp (hb.add (continuous_const.mul ha))).mul continuous_const).add
    ((continuous_sinh.comp (continuous_const.mul ha)).mul continuous_const)

theorem localAction_continuous (M : ℕ) (hη : Continuous η) (hv : Continuous v) (a b : Bool) :
    Continuous (fun p : T × EndSpace M => localAction (η p.1) (v p.1) p.2 a b) := by
  apply continuous_matrix
  intro i j
  simp only [localAction_apply]
  have he := hη.comp (continuous_fst (Y:=EndSpace M))
  have hw := hv.comp (continuous_fst (Y:=EndSpace M))
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (L_continuous he (hw.add he) _ _).mul (continuous_finsetSum _ fun _ _ =>
      ((continuous_apply_apply _ _).comp continuous_snd).mul
        (L_continuous he (hw.neg.sub (continuous_const.mul he)) _ _).neg)

theorem paths_joint (hη : Continuous η) (hv : Continuous v)
    (hc : Continuous (fun p : T × EndSpace M => Q p.1 p.2)) (k : ℕ) :
    Continuous (fun p : T × EndSpace M => paths (η p.1) (v p.1) (Q p.1) k p.2) := by
  induction k with
  | zero => simpa [paths] using hc
  | succ k ih =>
    simp only [paths]
    exact continuous_finsetSum _ fun i _ => ih.comp (continuous_fst.prodMk
      ((residue_continuous M).comp (localAction_continuous M hη hv i.1 i.2)))

theorem Conservation.near {s : T} (h : Conservation (η s) (v s) (Q s))
    (hp : Regular M (η s)) (hi : (η s).re=0) (hx : (v s).re≠0) (hs : ∀ G, 0 ≤ Q s G)
    (hη : Continuous η) (hv : Continuous v)
    (hc : Continuous (fun p : T × EndSpace M => Q p.1 p.2))
    (hQ : ∀ t (c : ℂ) (G : EndSpace M), Q t (c • G) = ‖c‖^2*Q t G) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ t in 𝓝 s, ∀ G : EndSpace M, G.trace=0 →
      paths (η t) (v t) (Q t) (3*M) G ≤ r*(factor M (η t) (v t) ^ (3*M)*Q t G) := by
  obtain ⟨c,hc₁,hc₂,hb⟩ := h.uniform hp hi hx hs
    (hc.comp (continuous_const.prodMk continuous_id)) (hQ s)
  obtain ⟨r,hcr,hr⟩ := exists_between hc₂
  let S' := sphere (0:EndSpace M) 1 ∩ {G : EndSpace M | G.trace=0}
  have hk : IsCompact S' := (isCompact_sphere _ _).inter_right
    (isClosed_eq (trace_continuous M) continuous_const)
  have hf : Continuous (fun p : T × EndSpace M => factor M (η p.1) (v p.1)) := by
    unfold factor scalar S
    fun_prop
  have he : ∀ᶠ t in 𝓝 s, ∀ G ∈ S', paths (η t) (v t) (Q t) (3*M) G <
      r*(factor M (η t) (v t) ^ (3*M)*Q t G) := by
    refine hk.eventually_forall_of_forall_eventually ?_
    intro G hG
    have hn : G ≠ 0 := by
      have h₁ := hG.1
      intro e
      simp [e] at h₁
    exact (isOpen_lt (paths_joint hη hv hc (3*M)) ((continuous_const (y:=r)).mul
      ((hf.pow _).mul hc))).eventually_mem ((hb G hG.2).trans_lt
        (mul_lt_mul_of_pos_right hcr (mul_pos (pow_pos (factor_pos M hi hx) _)
          (h.positive hp hi hx hs hn))))
  refine ⟨r,hc₁.trans hcr.le,hr,he.mono ?_⟩
  intro t ht G hG
  by_cases e : G=0
  · subst G
    have h₁ : Q t 0=0 := by simpa using hQ t 0 0
    have h₂ : paths (η t) (v t) (Q t) (3*M) 0=0 := by
      simpa using paths_smul (hQ t) (η t) (v t) (3*M) 0 0
    simp [h₁,h₂]
  let b := (‖G‖:ℂ)⁻¹
  have hg := norm_pos_iff.mpr e
  have hn : ‖b‖ = ‖G‖⁻¹ := by simp [b]
  have h₁ : b • G ∈ S' := by
    refine ⟨?_,by rw [Set.mem_ofPred_eq,trace_smul,hG,smul_zero]⟩
    rw [mem_sphere,dist_zero_right,norm_smul,hn,inv_mul_cancel₀ hg.ne']
  have h₂ := ht _ h₁
  rw [paths_smul (hQ t),hQ] at h₂
  apply le_of_mul_le_mul_left _ (show 0 < ‖b‖^2 by rw [hn];positivity)
  exact h₂.le.trans_eq (by ring)

end XXZ.Step61.Site.Fusion.Spin
end

/-! Step 69 §§3–4. Keep the initial auxiliary basis and write
the adjoint of the changed basis using its diagonal Hermitian metric.
The entries ρ_j are proportional to |t_j|⁻². -/
noncomputable section
open Complex Matrix Finset
open scoped ComplexConjugate
namespace XXZ.Step61.Site.Fusion.Spin
namespace MetricForm
variable {ι : Type} [Fintype ι]

def adj (d : ι → ℝ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => d j / (d i:ℂ) * conj (X j i)

omit [Fintype ι] in
theorem adj_smul (d : ι → ℝ) (X : Matrix ι ι ℂ) (c : ℂ) :
    adj d (c • X) = conj c • adj d X := by
  ext i j
  simp only [adj,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
  ring

omit [Fintype ι] in
theorem adj_adj {d : ι → ℝ} (h : ∀ i, 0 < d i) (X : Matrix ι ι ℂ) :
    adj d (adj d X) = X := by
  ext i j
  have hi : (d i:ℂ) ≠ 0 := ofReal_ne_zero.mpr (h i).ne'
  have hj : (d j:ℂ) ≠ 0 := ofReal_ne_zero.mpr (h j).ne'
  simp only [adj,Matrix.of_apply,map_mul,map_div₀,conj_ofReal,starRingEnd_self_apply]
  field_simp

theorem adj_mul {d : ι → ℝ} (h : ∀ i, 0 < d i) (X Y : Matrix ι ι ℂ) :
    adj d (X*Y) = adj d Y * adj d X := by
  ext i j
  simp only [adj,Matrix.of_apply,Matrix.mul_apply,map_sum,map_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  have hi : (d i:ℂ) ≠ 0 := ofReal_ne_zero.mpr (h i).ne'
  have hk : (d k:ℂ) ≠ 0 := ofReal_ne_zero.mpr (h k).ne'
  field_simp

variable {M : ℕ} {η ε v w : ℂ} {ρ : ℕ → ℝ}

structure Balance (M : ℕ) (η ε : ℂ) (ρ : ℕ → ℝ) : Prop where
  positive : ∀ k ≤ M, 0 < ρ k
  ratio : ∀ k < M, (ρ (k+1):ℂ) * p η (k+1) = ε * (ρ k:ℂ) * p η (M-k)
  sign : ε*ε=1
  real : conj ε = ε
  pure : conj η = -η

/-- The parameters used here are (z−(M+1)η)/2 and the same
expression with the initial w replaced by its complex conjugate. -/
def Mirror (M : ℕ) (η ε v w : ℂ) :=
  ∀ k ≤ M+1, conj (S η v (M+1-k)) = ε*S η w k

theorem Mirror.reverse (h : Mirror M η ε v w) (hb : Balance M η ε ρ) :
    Mirror M η ε w v := by
  intro k hk
  have he := congrArg conj (h (M+1-k) (by omega))
  rw [starRingEnd_self_apply,map_mul,hb.real,show M+1-(M+1-k)=k by omega] at he
  rw [he,←mul_assoc,hb.sign,one_mul]

theorem Mirror.scalar (h : Mirror M η ε v w) (hb : Balance M η ε ρ) :
    conj (Spin.scalar M η v) = Spin.scalar M η w := by
  have ha := h 0 (by omega)
  have hd := h (M+1) le_rfl
  simp only [Nat.sub_zero] at ha
  rw [Nat.sub_self] at hd
  have h₁ : S η v 0 = sinh v := by simp [S]
  have h₂ : S η w 0 = sinh w := by simp [S]
  rw [Spin.scalar,Spin.scalar,map_mul,ha,←h₁,hd,h₂,mul_mul_mul_comm,hb.sign,one_mul,mul_comm]

def weights (M : ℕ) (ρ : ℕ → ℝ) (q : State M) := ρ q.1.val

theorem Balance.state (h : Balance M η ε ρ) (q : State M) : 0 < weights M ρ q :=
  h.positive q.1.val (by omega)

theorem Balance.step (h : Balance M η ε ρ) (q : State M) :
    (weights M ρ (opposite q) : ℂ) * incoming η q =
      ε * (weights M ρ q : ℂ) * p η (depth q) := by
  by_cases e : depth q=0
  · simp [incoming,e,p_zero]
  rw [incoming,ite_eq_right e]
  obtain ⟨⟨k,hk⟩,b⟩ := q
  cases b <;> simp only [weights,opposite,depth,ite_true,Bool.false_eq_true,ite_false] at e ⊢
  · have hh := h.ratio (k-1) (by omega)
    rw [show k-1+1=k by omega,show M-(k-1)=M+1-k by omega] at hh
    rw [mul_assoc,hh,←mul_assoc,←mul_assoc,h.sign,one_mul]
  rw [min_eq_left (by omega : k+1 ≤ M),show M+1-(M-k)=k+1 by omega]
  exact h.ratio k (by omega)

theorem Balance.adjust (h : Balance M η ε ρ) (q : State M) :
    (weights M ρ (opposite q) : ℂ)/(weights M ρ q:ℂ) * incoming η q = ε*p η (depth q) := by
  have hn : (weights M ρ q:ℂ) ≠ 0 := ofReal_ne_zero.mpr (h.state q).ne'
  rw [div_mul_eq_mul_div,h.step,div_eq_iff hn]
  ring

set_option maxHeartbeats 480000 in
theorem adj_L (h : Balance M η ε ρ) (hm : Mirror M η ε v w) :
    adj (weights M ρ) (L M η (v+η)) = ε • (-L M η (-w-M*η)) := by
  ext q r
  have hq := depth_le q
  have ha : conj (S η (v+η) (M-depth q)) = ε*S η w (depth q) := by
    rw [←hm (depth q) (by omega),show M+1-depth q=M-depth q+1 by omega,s_succ]
    rw [S,show v+η+((M-depth q:ℕ):ℂ)*η = v+((M-depth q:ℕ):ℂ)*η+η by ring]
  have hd : S η (-w-M*η) (M-depth q) = -S η w (depth q) := by
    rw [S,S,Nat.cast_sub hq,←sinh_neg];congr 1;ring
  have hc : conj (incoming η q) = -incoming η q := by
    simp only [incoming,p]
    split
    · simp
    rw [←sinh_conj,map_mul,h.pure,map_natCast,mul_neg,sinh_neg]
  have hn : (weights M ρ q:ℂ) ≠ 0 := ofReal_ne_zero.mpr (h.state q).ne'
  have he :
      (weights M ρ r : ℂ)/(weights M ρ q:ℂ) *
        conj (S η (v+η) (M-depth r) * (if r=q then 1 else 0)) =
      ε * (S η w (depth q) * (if q=r then 1 else 0)) := by
    by_cases e : r=q
    · subst r
      simp [ha,hn]
    simp [e,Ne.symm e]
  have hf :
      (weights M ρ r : ℂ)/(weights M ρ q:ℂ) *
        conj (incoming η q * (if opposite q=r then 1 else 0)) =
      -(ε * (p η (depth q) * (if opposite q=r then 1 else 0))) := by
    by_cases e : opposite q=r
    · subst r
      simp [hc,h.adjust q]
    simp [e]
  simp only [adj,L,Matrix.of_apply,Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul]
  rw [incoming_eq η q r,map_add,mul_add,he,hf,hd]
  ring

theorem adj_inverse (h : Balance M η ε ρ) (hm : Mirror M η ε v w) :
    adj (weights M ρ) (-L M η (-v-M*η)) = ε • L M η (w+η) := by
  have he := congrArg (adj (weights M ρ)) (adj_L h (hm.reverse h))
  rw [adj_adj h.state,adj_smul,h.real] at he
  rw [he,smul_smul,h.sign,one_smul]

def auxAdj (ρ : ℕ → ℝ) (G : EndSpace M) : EndSpace M := adj (fun k => ρ k.val) G

theorem adj_spin (ρ : ℕ → ℝ) (G : EndSpace M) :
    adj (weights M ρ) (spinLift G) = spinLift (auxAdj ρ G) := by
  ext q r
  by_cases h : q.2=r.2
  · simp [adj,weights,spinLift,auxAdj,h]
  simp [adj,weights,spinLift,auxAdj,h,Ne.symm h]

theorem adj_action (h : Balance M η ε ρ) (hm : Mirror M η ε v w)
    (G : EndSpace M) (a b : Bool) :
    auxAdj ρ (localAction η v G a b) = localAction η w (auxAdj ρ G) b a := by
  have he := adj_mul h.state (L M η (v+η) * spinLift G) (-L M η (-v-M*η))
  rw [adj_mul h.state (L M η (v+η)) (spinLift G),adj_L h hm,adj_inverse h hm,adj_spin,mul_smul_comm,
    smul_mul_assoc,mul_smul_comm,smul_smul,h.sign,one_smul,←Matrix.mul_assoc] at he
  ext i j
  exact congrArg (fun X => X (i,b) (j,a)) he

end MetricForm
end XXZ.Step61.Site.Fusion.Spin
end

