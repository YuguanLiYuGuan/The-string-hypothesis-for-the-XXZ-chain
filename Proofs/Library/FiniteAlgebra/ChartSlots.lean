import XXZ.PhaseThreeChartRank

/-! Coefficient representatives in the exact complement from (1).
The omitted slots are the leading degrees of R λ^j, even if R has
repeated factors. -/
noncomputable section
open Polynomial Module Finset
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit
variable {m d n k : ℕ} {R : ℂ[X]}

abbrev Index (n m k : ℕ) := ↥(Limit.slots n m k)
abbrev Coordinates (n m k : ℕ) := Index n m k → ℂ
abbrev high (n m k : ℕ) := 2*n-(n-k*m)

def write (n m k : ℕ) : Coordinates n m k →ₗ[ℂ] ℂ[X] where
  toFun x := ∑ i : Index n m k, C (x i) * X^i.val
  map_add' := by
    intros
    simp only [Pi.add_apply,map_add,add_mul,sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,smul_eq_C_mul,
      mul_sum,mul_assoc]

theorem write_coeff (x : Coordinates n m k) (i : ℕ) :
    (write n m k x).coeff i = if h : i ∈ Limit.slots n m k then x ⟨i,h⟩ else 0 := by
  classical
  simp only [write,LinearMap.coe_mk,AddHom.coe_mk,finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  split
  next h =>
    rw [sum_eq_single_of_mem (⟨i,h⟩ : Index n m k) (mem_univ _)]
    · simp
    · intro j _ hji
      simp [show i ≠ j.val from fun h' => hji (Subtype.ext h'.symm)]
  next h =>
    apply sum_eq_zero
    intro j _
    simp [show i ≠ j.val from fun h' => h (h'.symm ▸ j.property)]

def representative (n m k : ℕ) : Coordinates n m k →ₗ[ℂ] Space (high n m k) :=
  (write n m k).codRestrict _ fun x => by
    rw [mem_degreeLT,degree_lt_iff_coeff_zero]
    intro i h
    rw [write_coeff,dite_eq_right (show i ∉ Limit.slots n m k from fun hi =>
      (mem_range.mp (mem_sdiff.mp hi).1).not_ge h)]

theorem representative_coeff (x : Coordinates n m k) (i : Index n m k) :
    (representative n m k x).val.coeff i.val = x i := by
  exact (write_coeff x i.val).trans (dite_eq_left i.property)

theorem representative_gap (x : Coordinates n m k) {j : ℕ} (hj : j < 2*k) :
    (representative n m k x).val.coeff (n-k*m+m*j) = 0 := by
  exact (write_coeff x _).trans (dite_eq_right (fun h =>
    (mem_sdiff.mp h).2 (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩)))

theorem transverse (hm : 0 < m) (hd : d.Coprime m)
    (hr : R ≠ 0) (ho : NoOrbit (orbitLambda m d) R)
    (hk : k*m ≤ n) (hdeg : R.natDegree = n-k*m) :
    Function.Injective ((bracket (angle d m) R _).comp (representative n m k)) := by
  have hsz : R.natDegree+2*k*(orbitLambda m d).natDegree = high n m k := by
    rw [hdeg,lambda_deg,Nat.mul_assoc]
    unfold high;omega
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let T := representative n m k x
  have ht : EqualShifts T.val R (angle d m) := fun u => sub_eq_zero.mp (congrFun hx u)
  have hmem : T.val ∈ degreeLT ℂ (R.natDegree+2*k*(orbitLambda m d).natDegree) := by
    rw [hsz];exact T.property
  have h0 : (⟨T.val,hmem⟩ : Space _) ∈ LinearMap.ker (bracket (angle d m) R _) :=
    LinearMap.mem_ker.mpr (by funext u; exact sub_eq_zero.mpr (ht u))
  rw [br_ker hm hd hr ho] at h0
  obtain ⟨t,he⟩ := h0
  have he' : R*t.val.comp (orbitLambda m d) = T.val := congrArg Subtype.val he
  have tz : t.val = 0 := by
    by_contra hne
    have hh := (natDegree_lt_iff_degree_lt hne).mpr (mem_degreeLT.mp t.property)
    have hc := representative_gap x hh
    have hn := Orbit.comp_ne (lambda_pos hm d) hne
    have hl : T.val ≠ 0 := he' ▸ mul_ne_zero hr hn
    have hd' : T.val.natDegree = n-k*m+m*t.val.natDegree := by
      rw [←he',natDegree_mul hr hn,natDegree_comp,hdeg,lambda_deg,Nat.mul_comm t.val.natDegree m]
    exact leadingCoeff_ne_zero.mpr hl ((congrArg T.val.coeff hd').trans hc)
  have hy : T.val = 0 := by rw [←he',tz,zero_comp,mul_zero]
  funext i
  rw [← representative_coeff x i]
  change T.val.coeff i.val = 0
  rw [hy,coeff_zero]

theorem representatives (hm : 0 < m) (hd : d.Coprime m)
    (hr : R ≠ 0) (ho : NoOrbit (orbitLambda m d) R)
    (hk : k*m ≤ n) (hdeg : R.natDegree = n-k*m) :
    LinearMap.range ((bracket (angle d m) R _).comp (representative n m k)) =
      LinearMap.range (bracket (angle d m) R (high n m k)) := by
  have hfin : FiniteDimensional ℂ (Space (high n m k)) :=
    (degreeLTEquiv ℂ _).symm.finiteDimensional
  apply Submodule.eq_of_le_of_finrank_eq (LinearMap.range_comp_le_range _ _)
  rw [LinearMap.finrank_range_of_inj (transverse hm hd hr ho hk hdeg),finrank_pi,
    Fintype.card_coe]
  have h := bracket_rank hm hd hr ho (2*k)
  have he : R.natDegree+2*k*m = high n m k := by
    rw [hdeg,Nat.mul_assoc]
    unfold high;omega
  rw [he] at h
  have hh := Limit.slots_card hm hk
  unfold high at *
  omega

end XXZ.Step61.Chart

