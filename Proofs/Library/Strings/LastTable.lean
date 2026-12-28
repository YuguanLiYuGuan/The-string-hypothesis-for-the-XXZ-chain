import StringsIX.LastSample

/-! Every eigenline with regular boundary values supplies an analytic
finite segment in the sense required by the local Rouché lemmas. -/
noncomputable section
namespace XXZ.StringsIX.LastPair
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open Set Complex Finset Filter XXZ.Step70.Angles.Contour
open scoped Topology
variable {K : Set ℂ} {M L s : ℕ} {per : Bool} {v : ℂ} {x : Param M}
  {t d : ℝ} {f : ℂ → ℂ}
set_option maxHeartbeats 1300000

def safe (per : Bool) (t : ℝ) (s : ℕ) (x : Param M) (U : Set ℂ) :=
  ∀ v ∈ U, ∀ j ≤ s+1, vertex per t x v j ≠ 0

def transfer (per : Bool) (L : ℕ) (t d b : ℝ) (f : ℂ → ℂ) (i j : ℕ) (v : ℂ) :=
  if per then Twisted.spec t b L f v i (j-i)
  else (Ends.mk t b d).spec L f v i (j-i)

theorem transfer_holo (per : Bool) (L : ℕ) (t d b : ℝ)
    (hf : ∀ z, AnalyticAt ℂ f z) (i j : ℕ) (hv : v.re ≠ 0) :
    AnalyticAt ℂ (transfer per L t d b f i j) v := by
  cases per
  · exact (Ends.mk t b d).spec_analytic hv hf L i _
  · exact Twisted.spec_analytic t b hv hf L i _

theorem transfer_eq (h : (Selection.equation per L M t x.1 d f).RealSolution x.2)
    (hv : v.re ≠ 0) (hn : ∀ j ≤ s+1, vertex per t x v j ≠ 0)
    (i j : ℕ) (hij : i < j) (hj : j ≤ s+1) :
    transfer per L t d x.1 f i j v =
      F (vertex per t x v) (weight per L t d x.1 v) i j := by
  have h' : i+(j-i) = j := Nat.add_sub_of_le hij.le
  have hj' : i+(j-i) ≤ s+1 := h'.trans_le hj
  cases per
  · have he := (Ends.mk t x.1 d).spec_eq (L:=L) (N:=M) (D:=s) (τ:=f)
      (f:=Wronskian.ends x.2) hv h.2.1 hn i (j-i) hj'
    rw [h'] at he
    exact he
  · have he := Twisted.spec_eq (L:=L) (N:=M) (K:=s) (τ:=f)
      (α:=t) (φ:=x.1) (f:=Wronskian.per x.2) hv h.2.1 hn i (j-i) hj'
    rw [h'] at he
    exact he

def table (hk : IsCompact K) (hv : ∀ z ∈ K, z.re ≠ 0)
    (hf : ∀ z, AnalyticAt ℂ f z)
    (h : (Selection.equation per L M t x.1 d f).RealSolution x.2)
    (hn : safe per t s x (frontier K)) : XXZ.Step70.Angles.Contour.Segment K 0 s where
  Q j z := vertex per t x z j
  h j z := weight per L t d x.1 z j
  T := transfer per L t d x.1 f
  compact := hk
  vertex j _ _ z _ := vertex_holo per t x j z
  vertex_ne j _ hj z hz := hn z hz j hj
  site j _ _ z hz := weight_analytic _ _ _ _ _ (hv z hz) j
  site_ne j _ _ z hz := weight_ne _ _ _ _ _ (hv z hz) j
  analytic i j _ _ _ z hz := transfer_holo _ _ _ _ _ hf i j (hv z hz)
  formula i j _ hij hj z hz := transfer_eq h
    (hv z (hk.isClosed.frontier_subset hz)) (hn z hz) i j hij hj

#print axioms transfer_eq
#print axioms table
end XXZ.StringsIX.LastPair
end
