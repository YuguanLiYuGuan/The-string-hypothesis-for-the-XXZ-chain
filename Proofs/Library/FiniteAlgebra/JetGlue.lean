import XXZ.PhaseThreeJetOrbit

/-! Step 61 resolve §5. For monic branches the first jets already
determine Q. The trace identity then fixes the other polynomial in the
specified representative. No simplicity of the individual roots of Q is used. -/
noncomputable section
open Complex Polynomial Filter Finset
open scoped Topology
namespace XXZ.Step61.Chart.FirstOrder
open Step37 FcWronskian Step60.Fusion Orbit
variable {n m d : ℕ} {α : ℂ} {P Q : ℂ → ℂ[X]} {T U : ℂ → ℂ → ℂ}

theorem const_multiple {A B : ℂ[X]} (hb : B ≠ 0) (h : wronskian B A = 0) :
    ∃ w : ℂ, A = C w * B :=
  (simple_pole (A:=A) (c:=0) (t:=0) hb (by rw [h];simp)).2

theorem equal_Q (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m)
    (hp : Branch n (angle d m) P T) (hq : Branch n (angle d m) Q U)
    (h : EqualJet (angle d m) T U) : P (angle d m) = Q (angle d m) := by
  let z := angle d m
  have hr := hq.monic.self_of_nhds
  have hs : sinh z ≠ 0 := by
    simpa only [Nat.cast_one,one_mul] using angle_regular (show 0 < m by omega) hd 1 (by omega) hm
  have hh : wronskian (Q z) (P z) = 0 := by
    by_contra hne
    let S (j : Fin (m+1)) := {v : ℂ | (Q z).eval (spot v j z) ≠ 0}
    have hdense : Dense (⋂ j, S j) := by
      have hi (j : Fin (m+1)) : IsOpen (S j) ∧ Dense (S j) := by
        have hh : (2*((j.val:ℂ)*z))/2 = j.val*z := by ring
        simpa only [S,spot,s,hh] using And.intro
          (open_eval (2*((j.val:ℂ)*z)) (Q z))
          (dense_eval (2*((j.val:ℂ)*z)) (Q z) hr.monic.ne_zero)
      exact dense_iInter_of_isOpen (fun j => (hi j).1) (fun j => (hi j).2)
    have ha := (dense_eval 0 _ hne).inter_of_isOpen_left hdense (open_eval _ _)
    obtain ⟨v,hv,hv',hw⟩ := dense_iff_inter_open.mp ha
      {v : ℂ | 0 < v.re} (isOpen_lt continuous_const continuous_re) ⟨1,by simp⟩
    have hs' := zero_at hn (by omega : 0 < m) hs (angle_re d m)
      (angle_eq (show 0 < m by omega) d) hp hq h (show 0<v.re from hv)
      (fun i hi => Set.mem_iInter.mp hw ⟨i,by omega⟩)
    exact hv' (by simpa only [zero_div,add_zero,s] using hs')
  obtain ⟨w,hw⟩ := const_multiple hr.monic.ne_zero hh
  have ha := hp.monic.self_of_nhds
  have hc := congrArg (fun p : ℂ[X] => p.coeff n) hw
  dsimp only [z] at hc hw
  have hA : (P (angle d m)).coeff n = 1 := by rw [← ha.natDegree_eq,coeff_natDegree,ha.leadingCoeff_eq]
  have hB : (Q (angle d m)).coeff n = 1 := by rw [← hr.natDegree_eq,coeff_natDegree,hr.leadingCoeff_eq]
  rw [coeff_C_mul,hA,hB,mul_one] at hc
  rwa [← hc,map_one,one_mul] at hw

theorem second_unique {A B V V' : ℂ[X]} (hm : 2 ≤ m) (hd : d.Coprime m)
    (h : AtAngle n m d 0 1 A B V) (g : AtAngle n m d 0 1 A B V') :
    V = V' := by
  obtain ⟨R,F,J,hR,hF,hr,hb,hv,_,_,_,hf,-⟩ := h.factorization hm hd
  obtain ⟨R',F',J',hR',hF',hr',hb',hv',_,_,_,hf',-⟩ := g.factorization hm hd
  have hz : 0 < (orbitLambda m d).natDegree := by
    rw [(lambda_lead (by omega : 0 < m) d).2]; omega
  obtain ⟨rfl,rfl⟩ := NoOrbit.unique hz hr hr' hR hR' hF.ne_zero hF'.ne_zero
    (hb.symm.trans hb')
  have he := TraceAt.unique (by omega : 0 < m) hR.ne_zero hf hf'
  have ht : wronskian F (J-J') = 0 := by
    rw [rhs,rhs] at he
    have hc := mul_left_cancel₀ (show C ((-1:ℂ)^d)*X ≠ (0:ℂ[X]) by simp)
      (add_left_cancel he)
    rw [sub_eq_add_neg,wronskian_add_right,wronskian_neg_right,hc,add_neg_cancel]
  obtain ⟨w,hw⟩ := const_multiple hF.ne_zero ht
  have hdiff : V-V' = C w * B := by
    rw [hv,hv',← mul_sub,← sub_comp,hw,mul_comp,C_comp,hb]
    ring
  have hu := congrArg (fun p : ℂ[X] => p.coeff n) hdiff
  have hB : B.coeff n = 1 := by rw [← h.degree,coeff_natDegree,h.monic.leadingCoeff]
  rw [coeff_sub,h.repr,g.repr,coeff_C_mul,hB,mul_one,sub_zero] at hu
  apply sub_eq_zero.mp
  rw [hdiff,← hu,map_zero,zero_mul]

theorem separates (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m)
    {A V V' : ℂ[X]} (hp : Branch n (angle d m) P T)
    (hq : Branch n (angle d m) Q U)
    (p : AtAngle n m d 0 1 A (P (angle d m)) V)
    (q : AtAngle n m d 0 1 A (Q (angle d m)) V') (h : EqualJet (angle d m) T U) :
    P (angle d m) = Q (angle d m) ∧ V = V' := by
  have he := equal_Q hn hm hd hp hq h
  rw [he] at p
  exact ⟨he,second_unique hm hd p q⟩

end XXZ.Step61.Chart.FirstOrder

