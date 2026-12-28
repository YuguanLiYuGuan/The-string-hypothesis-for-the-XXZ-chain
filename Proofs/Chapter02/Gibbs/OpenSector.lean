import AnnalsGibbs.OpenResult

/-! The transfer matrix restricts to the fixed particle sector.
The normalized creation factors coincide with Generic.Chain.B. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ}

variable {l : List (Fin L)} {η : ℂ} (θ : Fin L → ℂ) (p q u : ℂ)

theorem ice (l : List (Fin L)) (η : ℂ) (a : Bool) (s m : Word L)
    (h : monodromy l η θ q u a a s m ≠ 0) : s.card = m.card := by
  have h0 (b : Bool) (k : ℂ) (hn : (k • (T l η θ u a b * back l η θ u b a)) s m ≠ 0) :
      s.card = m.card := by
    rw [Matrix.smul_apply,Matrix.mul_apply,smul_eq_mul] at hn
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
    have ha := ABA.ice _ _ _ _ _ _ _ _ (left_ne_zero_of_mul hj)
    have hb := ABA.ice l.reverse η (-θ) u b a j m (right_ne_zero_of_mul hj)
    omega
  by_contra he
  have h1 (b : Bool) (k : ℂ) : (k • (T l η θ u a b * back l η θ u b a)) s m = 0 :=
    Classical.byContradiction fun hh => he (h0 b k hh)
  cases a
  · rw [(diagonal η θ q u l).1,Matrix.add_apply,h1,h1,add_zero] at h
    contradiction
  · rw [(diagonal η θ q u l).2,Matrix.add_apply,h1,h1,add_zero] at h
    contradiction

def transfer (N : ℕ) (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (p q u : ℂ) :
    Matrix (Sector L N) (Sector L N) ℂ :=
  (tau l η θ p q u).submatrix Subtype.val Subtype.val

theorem restrict {N : ℕ} (l : List (Fin L)) (η : ℂ) (w : Word L → ℂ) (s : Sector L N) :
    (transfer N l η θ p q u *ᵥ fun m => w m.val) s = (tau l η θ p q u *ᵥ w) s.val := by
  let F := fun m : Word L => tau l η θ p q u s.val m * w m
  have he : ∀ m : {m : Word L // ¬ m.card = N}, F m.val = 0 := by
    intro m
    have hz (a : Bool) : monodromy l η θ q u a a s.val m.val = 0 := by
      by_contra h
      exact m.property ((ice θ q u l η a s.val m.val h).symm.trans s.property)
    simp [F,tau,A,D,hz]
  have hh := Fintype.sum_subtype_add_sum_subtype (fun m : Word L => m.card = N) F
  rw [Finset.sum_eq_zero (fun i _ => he i),add_zero] at hh
  exact hh

def creation (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (q u : ℂ) :=
  Block.creation l l.reverse η u (b q u) (b q (-u)) θ

theorem normalize {I : Type} (l : List (Fin L)) (η : ℂ) (v : I → ℂ) (s : List I) :
    (s.map fun i => B (monodromy l η θ q (v i))).prod =
    (sinh η)^s.length • (s.map fun i => creation l η θ q (v i)).prod := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have h : B (monodromy l η θ q (v i)) = sinh η • creation l η θ q (v i) := rfl
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,h,ih,smul_mul_assoc,
      mul_smul_comm,smul_smul,List.length_cons,pow_succ']

variable {N : ℕ} (s : Sector L N) (v : s.val → ℂ)

theorem on_shell (hl : l.Nodup) (hall : ∀ i, i ∈ l) (he : sinh η ≠ 0)
    (hv : ∀ i j, i ≠ j → Regular η (v i) (v j)) (hb : Bethe η θ p q v)
    (hr : r η u ≠ 0) (hu : ∀ i, Regular η u (v i)) :
    let ψ := vector s (fun i => creation l η θ q (v i))
    (poly η v Finset.univ u * t η u) • (transfer N l η θ p q u *ᵥ ψ) =
      numerator η θ p q v u • ψ := by
  have h := full hl hall θ p q v hv hb u hr hu
  dsimp only at h
  rw [normalize θ q l η v] at h
  let y := (Finset.univ.toList.map fun i => creation l η θ q (v i)).prod *ᵥ vac L
  have hh : (poly η v Finset.univ u * t η u) • (tau l η θ p q u *ᵥ y) =
      numerator η θ p q v u • y := by
    apply smul_right_injective _ (pow_ne_zero (Finset.univ : Finset s.val).toList.length he)
    dsimp only
    rw [smul_mulVec,mulVec_smul,smul_comm (poly η v Finset.univ u * t η u),
      smul_comm (numerator η θ p q v u)] at h
    exact h
  funext m
  rw [Pi.smul_apply]
  change _ • (transfer N l η θ p q u *ᵥ fun j => y j.val) m = _
  rw [restrict]
  exact congrFun hh m.val

#print axioms ice
#print axioms restrict
#print axioms normalize
#print axioms on_shell

end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
